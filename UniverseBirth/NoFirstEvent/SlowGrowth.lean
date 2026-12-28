/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.Growth
public import UniverseBirth.NoFirstEvent.Sparse

/-!
# Theorem A when the growth rate comes close to zero
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open Expansion

variable {E : Expansion} {d : ℕ}

/-- The events up to time `s` with position in the ball of radius `r` about `c`. -/
def column (E : Expansion) (d : ℕ) (s r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    Set (E.Spacetime d) := {p | p.time ∈ Iic s ∧ p.position ∈ Metric.closedBall c r}

lemma measurableSet_column (s r : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet (column E d s r c) :=
  (measurable_time measurableSet_Iic).inter (measurable_position measurableSet_closedBall)

/-- The volume of the unit ball. -/
noncomputable def unitVol (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

lemma unitVol_pos (d : ℕ) : 0 < unitVol d :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma vol_column (hE : E.FinitePasts d) {s r : ℝ} (hs : s ∈ E.I) (hr : 0 ≤ r)
    (c : EuclideanSpace ℝ (Fin d)) :
    E.vol d (column E d s r c) = ENNReal.ofReal (E.v d s * (unitVol d * r ^ d)) := by
  have h1 : volume (Metric.closedBall c r) = ENNReal.ofReal (unitVol d * r ^ d) := by
    rw [Measure.addHaar_closedBall volume c hr, finrank_euclideanSpace_fin, mul_comm,
      ENNReal.ofReal_mul (unitVol_pos d).le, unitVol, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [column, vol_prod measurableSet_Iic measurableSet_closedBall, h1,
    ENNReal.ofReal_mul (show 0 ≤ E.v d s from ENNReal.toReal_nonneg), v,
    ENNReal.ofReal_toReal (V_lt_top hE hs).ne]
  rfl

/-- The past of an event contains a column. -/
lemma column_subset {s r : ℝ} (hs : s ∈ E.I) {c : EuclideanSpace ℝ (Fin d)} {x : E.Spacetime d}
    (hsx : s ≤ x.time) (hx : ‖x.position - c‖ ≤ 1 / 2) (hr : r + 1 / 2 ≤ E.eta s x.time) :
    column E d s r c ⊆ Iic x := by
  intro p hp
  have h1 : p.time ≤ s := hp.1
  have h2 : ‖p.position - c‖ ≤ r := by rw [← dist_eq_norm]; exact hp.2
  refine le_def.2 ⟨h1.trans hsx, ?_⟩
  have h3 := eta_mono p.time_mem hs x.time_mem x.time_mem h1 le_rfl
  have h4 : ‖x.position - p.position‖ ≤ ‖x.position - c‖ + ‖p.position - c‖ := by
    rw [← sub_sub_sub_cancel_right _ _ c]; exact norm_sub_le _ _
  linarith

/-- `(b - a) e^{-kb/8} ≤ (128/k²) (1/a - 1/b)`. -/
lemma step_le {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) :
    (b - a) * Real.exp (-(k * b / 8)) ≤ 128 / k ^ 2 * (1 / a - 1 / b) := by
  have hb := ha.trans_le hab
  have h1 : Real.exp (-(k * b / 8)) ≤ 128 / (k * b) ^ 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have := Real.quadratic_le_exp_of_nonneg (x := k * b / 8) (by positivity)
    have h2 : 0 < k * b := by positivity
    nlinarith
  refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans ?_
  have h2 : 1 / a - 1 / b - (b - a) / b ^ 2 = (b - a) ^ 2 / (a * b ^ 2) := by field_simp
  have h3 : 0 ≤ (b - a) ^ 2 / (a * b ^ 2) := by positivity
  have h4 : (b - a) * (128 / (k * b) ^ 2) = 128 / k ^ 2 * ((b - a) / b ^ 2) := by field_simp
  rw [h4]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {X : Ω → Set (E.Spacetime d)}

/-- **The bound on `m_K`.** -/
lemma sparse_bound (hE : E.FinitePasts d) (hX : IsPoissonProcess (E.vol d) Pr X) {t₁ C C₂ : ℝ}
    (h : E.Late t₁ C) (hC₂ : 1 ≤ C₂)
    (hv : ∀ s t, t₁ ≤ s → s ≤ t → 1 ≤ E.eta t₁ s → E.eta s t ≤ 2 → E.v d t ≤ C₂ * E.v d s)
    {s₀ t₀ δ : ℝ} (hs₀ : t₁ ≤ s₀) (hst : s₀ ≤ t₀) (hδ : 1 ≤ δ) (hη : E.eta s₀ t₀ = δ)
    (h3 : 3 ≤ E.eta t₁ t₀) (hhalf : E.v d t₀ / 2 ≤ E.v d s₀) {K : ℕ}
    (hK : 2 * (K : ℝ) ≤ E.v d t₀ / 2 * (unitVol d * (δ / 2) ^ d)) {T : ℝ} (hT : T ∈ E.I)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) :
    ∫⁻ ω, ((sparse (X ω) T Q K).encard : ℝ≥0∞) ∂Pr
      ≤ ENNReal.ofReal (E.v d t₀ + 128 / (unitVol d * (1 / 2) ^ d / C₂) ^ 2 * (1 / E.v d t₀))
        * volume Q := by
  have ht₀ := hs₀.trans hst
  have hv₀ : 0 < E.v d t₀ := h.v_pos hE ht₀ (by linarith)
  set k := unitVol d * (1 / 2) ^ d / C₂
  have hk : 0 < k := by have := unitVol_pos d; positivity
  rcases eq_or_ne (volume Q) ∞ with hQf | hQf
  · rw [hQf, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQf : volume Q < ∞ := lt_top_iff_ne_top.2 hQf
  choose u hu1 hu2 using fun j : ℕ => h.exists_eta_ge ht₀ (Nat.cast_nonneg j)
  have htI := h.mem t₀ ht₀
  have huI : ∀ j, u j ∈ E.I := fun j => h.mem _ (ht₀.trans (hu1 j))
  have hu0 : u 0 = t₀ := by
    rcases (hu1 0).eq_or_lt with h4 | h4
    · exact h4.symm
    · have := eta_pos htI (huI 0) h4
      rw [hu2 0] at this; simp at this
  have hule : ∀ j, u j ≤ u (j + 1) := fun j => by
    by_contra hc
    push Not at hc
    have := eta_mono htI htI (huI (j + 1)) (huI j) le_rfl hc.le
    rw [hu2, hu2] at this; push_cast at this; linarith
  have hstep : ∀ j, E.eta (u j) (u (j + 1)) = 1 := fun j => by
    have := eta_add htI (huI j) (huI (j + 1))
    rw [hu2, hu2] at this; push_cast at this; linarith
  have hvu : ∀ j, 0 < E.v d (u j) := fun j => hv₀.trans_le (v_mono hE htI (huI j) (hu1 j))
  -- induction on the number of steps
  have key : ∀ N : ℕ, ∃ G : Ω → ℝ≥0∞, Measurable G ∧
      (∀ ω, ((sparse (X ω) (u N) Q K).encard : ℝ≥0∞) ≤ G ω) ∧ ∫⁻ ω, G ω ∂Pr ≤
        ENNReal.ofReal (E.v d t₀ + 128 / k ^ 2 * (1 / E.v d t₀ - 1 / E.v d (u N))) * volume Q := by
    intro N
    induction N with
    | zero =>
      let A : Set (E.Spacetime d) := {p | p.time ∈ Iic t₀ ∧ p.position ∈ Q}
      have hA : MeasurableSet A := (measurable_time measurableSet_Iic).inter (measurable_position hQ)
      have hAv : E.vol d A = ENNReal.ofReal (E.v d t₀) * volume Q := by
        rw [v, ENNReal.ofReal_toReal (V_lt_top hE htI).ne]
        exact vol_prod measurableSet_Iic hQ
      have hAf : E.vol d A < ∞ := by
        rw [hAv]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQf
      refine ⟨_, measurable_encard hX hA, fun ω => ?_, ?_⟩
      · have : sparse (X ω) (u 0) Q K ⊆ X ω ∩ A := fun x hx => ⟨hx.1, hu0 ▸ hx.2.1, hx.2.2.1⟩
        exact_mod_cast encard_le_encard this
      · rw [lintegral_encard hX hA hAf, hAv, hu0, sub_self, mul_zero, add_zero]
    | succ N ih =>
      obtain ⟨G, hG1, hG2, hG3⟩ := ih
      have hN3 : 3 ≤ E.eta t₁ (u N) :=
        h3.trans (eta_mono (h.mem _ le_rfl) (h.mem _ le_rfl) htI (huI N) le_rfl (hu1 N))
      obtain ⟨r, hr1, hr2, hr3⟩ := h.exists_eta_before (ht₀.trans (hu1 N)) zero_le_one
        (by linarith)
      have hrI := h.mem r hr1
      have hsI := h.mem s₀ hs₀
      have hr4 : E.v d (u (N + 1)) ≤ C₂ * E.v d r := by
        refine hv r _ hr1 (hr2.trans (hule N)) ?_ ?_
        · have := eta_add (h.mem _ le_rfl) hrI (huI N); linarith
        · have := eta_add hrI (huI N) (huI (N + 1)); rw [hstep, hr3] at this; linarith
      have hω := unitVol_pos d
      let P : EuclideanSpace ℝ (Fin d) → Set (E.Spacetime d) := fun c =>
        column E d s₀ (δ / 2) c ∪ column E d r (1 / 2) c
      have hc1 := fun c => vol_column hE hsI (r := δ / 2) (by linarith) c
      have hc2 := fun c => vol_column hE hrI (r := 1 / 2) (by norm_num) c
      have hPf : ∀ c, E.vol d (P c) < ∞ := fun c => by
        refine (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
        · rw [hc1]; exact ENNReal.ofReal_lt_top
        · rw [hc2]; exact ENNReal.ofReal_lt_top
      have hP1 : ∀ c, E.v d s₀ * (unitVol d * (δ / 2) ^ d) ≤ (E.vol d (P c)).toReal := fun c => by
        rw [← ENNReal.ofReal_le_iff_le_toReal (hPf c).ne, ← hc1 c]
        exact measure_mono subset_union_left
      have hP2 : ∀ c, E.v d r * (unitVol d * (1 / 2) ^ d) ≤ (E.vol d (P c)).toReal := fun c => by
        rw [← ENNReal.ofReal_le_iff_le_toReal (hPf c).ne, ← hc2 c]
        exact measure_mono subset_union_right
      have hslab : slab E d (Ioc (u N) (u (N + 1)))
          = ENNReal.ofReal (E.v d (u (N + 1)) - E.v d (u N)) :=
        slab_Ioc hE (huI N) (huI (N + 1)) (hule N)
      obtain ⟨g, hg1, hg2, hg3⟩ := lintegral_slab_few hX (J := Ioc (u N) (u (N + 1)))
        measurableSet_Ioc (by rw [hslab]; exact ENNReal.ofReal_lt_top) hQ hQf (K := K)
        (e := k * E.v d (u (N + 1))) P
        (fun c => (measurableSet_column _ _ _).union (measurableSet_column _ _ _)) hPf
        (fun c p hp hpJ => by
          have h5 : p.time ≤ u N := by
            rcases hp with hp | hp
            · exact le_trans hp.1 (hst.trans (hu1 N))
            · exact le_trans hp.1 hr2
          exact absurd hpJ.1 (not_lt.2 h5))
        (fun c x hxJ hxc => by
          have h5 : u N ≤ x.time := hxJ.1.le
          refine union_subset (column_subset hsI (hst.trans ((hu1 N).trans h5)) hxc ?_)
            (column_subset hrI (hr2.trans h5) hxc ?_)
          · have := eta_mono hsI hsI htI x.time_mem le_rfl ((hu1 N).trans h5)
            linarith
          · have := eta_mono hrI hrI (huI N) x.time_mem le_rfl h5
            linarith)
        (fun c => by
          refine hK.trans ((mul_le_mul_of_nonneg_right hhalf (by positivity)).trans (hP1 c)))
        (fun c => by
          refine le_trans ?_ (hP2 c)
          have h5 : k * E.v d (u (N + 1)) ≤ k * (C₂ * E.v d r) := mul_le_mul_of_nonneg_left hr4 hk.le
          have h6 : k * (C₂ * E.v d r) = E.v d r * (unitVol d * (1 / 2) ^ d) := by
            simp only [k]; field_simp
          linarith)
      refine ⟨fun ω => G ω + g ω, hG1.add hg1, fun ω => ?_, ?_⟩
      · have h5 : sparse (X ω) (u (N + 1)) Q K ⊆ sparse (X ω) (u N) Q K ∪
            {x ∈ X ω | x.time ∈ Ioc (u N) (u (N + 1)) ∧ x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K} := by
          rintro x ⟨h1, h2, h3, h4⟩
          rcases le_or_gt x.time (u N) with h5 | h5
          · exact Or.inl ⟨h1, h5, h3, h4⟩
          · exact Or.inr ⟨h1, ⟨h5, h2⟩, h3, h4⟩
        refine le_trans ?_ (add_le_add (hG2 ω) (hg2 ω))
        exact_mod_cast (encard_le_encard h5).trans (encard_union_le _ _)
      · rw [lintegral_add_left hG1]
        refine (add_le_add hG3 hg3).trans ?_
        have hle := v_mono (d := d) hE (huI N) (huI (N + 1)) (hule N)
        have h6 := step_le (hvu N) hle hk
        have h7 : 0 ≤ 128 / k ^ 2 * (1 / E.v d t₀ - 1 / E.v d (u N)) := by
          have := one_div_le_one_div_of_le hv₀ (v_mono (d := d) hE htI (huI N) (hu1 N))
          exact mul_nonneg (by positivity) (by linarith)
        rw [hslab, mul_right_comm, ← add_mul, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        have h8 : 128 / k ^ 2 * (1 / E.v d t₀ - 1 / E.v d (u (N + 1)))
            = 128 / k ^ 2 * (1 / E.v d t₀ - 1 / E.v d (u N))
              + 128 / k ^ 2 * (1 / E.v d (u N) - 1 / E.v d (u (N + 1))) := by ring
        linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (E.eta t₀ T)
  have hTN : T ≤ u N := by
    by_contra hc
    push Not at hc
    have h5 := eta_add htI (huI N) hT
    have h6 := eta_pos (huI N) hT hc
    rw [hu2] at h5; linarith
  obtain ⟨G, -, hG2, hG3⟩ := key N
  refine (lintegral_mono (g := G) fun ω => ?_).trans (hG3.trans ?_)
  · have : sparse (X ω) T Q K ⊆ sparse (X ω) (u N) Q K := fun x hx =>
      ⟨hx.1, hx.2.1.trans hTN, hx.2.2⟩
    exact le_trans (ENat.toENNReal_le.2 (encard_le_encard this)) (hG2 ω)
  · refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : 0 ≤ 1 / E.v d (u N) := by have := hvu N; positivity
    have h5 : 0 ≤ 128 / k ^ 2 := by positivity
    nlinarith

/-- **Theorem A (No first event), first case**: `liminf 𝗁 = 0`, that is, `ℓ = V / a^{d+1}` is
unbounded at late times. It contains the static universe (`oneE_no_birth`) and, by the computation
`ℓ = t^(1-s) / (s d + 1)`, not formalized here, `a = t^s` for `-1/d < s < 1`. -/
theorem theoremA_slow (d : ℕ) (hd : 1 ≤ d) (E : Expansion) (hmin : E.tmin = 0) (hmax : E.tmax = ⊤)
    (hE : E.FinitePasts d) (hC : ∃ t₁ C : ℝ, ∀ᵐ t, t₁ ≤ t → |deriv E.a t| ≤ C)
    (hslow : ∀ L t₀ : ℝ, ∃ t, t₀ ≤ t ∧ L < E.ell d t)
    (Ω : Type u) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : Ω → Set (E.Spacetime d)) (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, (¬ ∃ μ : Measure (ℕ → X ω), IsOrderInvariant μ) ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded B → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ,
        ∀ D : Finset (X ω), IsLowerSet (D : Set (X ω)) → K ≤ D.card → firstIn D B ≤ ε := by
  obtain ⟨t', C', hC'⟩ := hC
  obtain ⟨t₁, C, h⟩ : ∃ t₁ C, E.Late t₁ C := by
    refine ⟨max t' 1, |C'|, fun t ht => ⟨?_, ?_⟩, abs_nonneg _, ?_⟩
    · rw [hmin]
      exact_mod_cast one_pos.trans_le ((le_max_right _ _).trans ht)
    · rw [hmax]; exact EReal.coe_lt_top t
    · filter_upwards [hC'] with t ht h
      exact (ht ((le_max_left _ _).trans h)).trans (le_abs_self _)
  obtain ⟨C₂, hC₂, hv⟩ := h.exists_v_le (d := d) hE
  obtain ⟨tr, htr1, htr2⟩ := h.exists_eta_ge le_rfl zero_le_one
  have hvr : 0 < E.v d tr := h.v_pos hE htr1 htr2.ge
  have hω := unitVol_pos d
  set ω₀ := unitVol d
  set k := ω₀ * (1 / 2) ^ d / C₂
  have hk : 0 < k := by positivity
  let δ₀ : ℝ := 2 + 8 / (E.v d tr * ω₀)
  have hδ₀ : 2 ≤ δ₀ := by have : 0 < 8 / (E.v d tr * ω₀) := by positivity
                          simp only [δ₀]; linarith
  -- the scales
  have hex : ∀ m : ℕ, ∃ s₀ t₀ : ℝ, t₁ ≤ s₀ ∧ s₀ ≤ t₀ ∧ E.eta s₀ t₀ = m + δ₀ ∧ 3 ≤ E.eta t₁ t₀ ∧
      E.v d t₀ / 2 ≤ E.v d s₀ ∧ E.v d tr ≤ E.v d t₀ := by
    intro m
    have hδ : 0 ≤ (m : ℝ) + δ₀ := by positivity
    obtain ⟨t₂, h1, h2⟩ := h.exists_eta_ge le_rfl (by linarith : 0 ≤ (m : ℝ) + δ₀ + 3)
    obtain ⟨t₀, h3, h4⟩ := hslow (2 * (Real.exp (C * (m + δ₀)) ^ (d + 1) * (m + δ₀))) (max t₂ tr)
    have h5 := h1.trans ((le_max_left _ _).trans h3)
    have h6 : (m : ℝ) + δ₀ + 3 ≤ E.eta t₁ t₀ := h2 ▸ eta_mono (h.mem _ le_rfl) (h.mem _ le_rfl)
      (h.mem _ h1) (h.mem _ h5) le_rfl ((le_max_left _ _).trans h3)
    obtain ⟨s₀, h7, h8, h9⟩ := h.exists_eta_before h5 hδ (by linarith)
    refine ⟨s₀, t₀, h7, h8, h9, by linarith, h.half_le_v hE h7 h8 ?_,
      v_mono hE (h.mem _ htr1) (h.mem _ h5) ((le_max_right _ _).trans h3)⟩
    rw [h9]
    rw [ell, lt_div_iff₀ (pow_pos (h.a_pos h5) _)] at h4
    have : (E.V d t₀).toReal = E.v d t₀ := rfl
    rw [this] at h4
    rw [mul_pow]
    linarith
  choose s t hs hst hη h3 hhalf hvt using hex
  let x : ℕ → ℝ := fun m => E.v d (t m) * (ω₀ * ((m + δ₀) / 2) ^ d) / 4
  have hvt0 : ∀ m, 0 < E.v d (t m) := fun m => hvr.trans_le (hvt m)
  have hxlow : ∀ m, E.v d (t m) * ω₀ * (m + δ₀) / 8 ≤ x m := fun m => by
    have h1 : (1 : ℝ) ≤ (m + δ₀) / 2 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have h2 : ((m : ℝ) + δ₀) / 2 ≤ ((m + δ₀) / 2) ^ d := by
      calc ((m : ℝ) + δ₀) / 2 = ((m + δ₀) / 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ h1 hd
    have h4 : 0 < E.v d (t m) * ω₀ := mul_pos (hvt0 m) hω
    simp only [x]
    nlinarith
  have hx1 : ∀ m, 1 ≤ x m := fun m => by
    refine le_trans ?_ (hxlow m)
    have h1 : 8 / (E.v d tr * ω₀) ≤ m + δ₀ := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp only [δ₀]; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : E.v d tr * ω₀ ≤ E.v d (t m) * ω₀ := mul_le_mul_of_nonneg_right (hvt m) hω.le
    have h4 : (0 : ℝ) ≤ m + δ₀ := by positivity
    nlinarith
  let K : ℕ → ℕ := fun m => ⌊x m⌋₊
  have hK0 : ∀ m, 0 < K m := fun m => Nat.floor_pos.2 (hx1 m)
  have hKx : ∀ m, x m / 2 ≤ K m := fun m => by
    have h1 := Nat.lt_floor_add_one (x m)
    have h2 : (1 : ℝ) ≤ K m := by exact_mod_cast hK0 m
    change x m < (K m : ℝ) + 1 at h1
    linarith
  let μ : ℕ → ℝ := fun m => E.v d (t m) + 128 / k ^ 2 * (1 / E.v d (t m))
  have hμ : ∀ m, 0 ≤ μ m := fun m => by have := hvt0 m; positivity
  refine escapes_of_sparse hE hX (K := K) (μ := μ) hK0 hμ ?_ fun m T hT Q hQ => ?_
  · -- `μ / K → 0`
    let c := 16 / ω₀ * (1 + 128 / k ^ 2 / E.v d tr ^ 2)
    have h1 : Tendsto (fun m : ℕ => c / ((m : ℝ) + δ₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun m => div_nonneg (hμ m) (Nat.cast_nonneg _)) (fun m => ?_) h1
    have hv0 := hvt0 m
    have hδ : (0 : ℝ) < m + δ₀ := by positivity
    have h2 : E.v d (t m) * ω₀ * (m + δ₀) / 16 ≤ K m := by linarith [hKx m, hxlow m]
    have h4 : 0 < E.v d (t m) * ω₀ * (m + δ₀) / 16 := by positivity
    refine (div_le_div_of_nonneg_left (hμ m) h4 h2).trans ?_
    have h5 : μ m / (E.v d (t m) * ω₀ * (m + δ₀) / 16)
        = 16 / ω₀ * (1 + 128 / k ^ 2 / E.v d (t m) ^ 2) / (m + δ₀) := by
      simp only [μ]; field_simp
    rw [h5]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hδ.le
    have h6 : 128 / k ^ 2 / E.v d (t m) ^ 2 ≤ 128 / k ^ 2 / E.v d tr ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hvr.le (hvt m) 2)
    linarith
  · refine sparse_bound hE hX h hC₂ hv (hs m) (hst m) ?_ (hη m) (h3 m) (hhalf m) ?_ hT hQ
    · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · have h1 : (K m : ℝ) ≤ x m := Nat.floor_le (zero_le_one.trans (hx1 m))
      simp only [x] at h1
      linarith

end UniverseBirth
