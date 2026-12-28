/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Volume.GridSum

/-!
# The gap between the two means
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m m' : ℕ}

/-- A future causal vector has a large time in every frame. -/
lemma boost_t_ge (p : EuclideanSpace ℝ (Fin d)) {z : Mink d} (hz : 0 ≤ z) :
    z.t / (2 * lf p) ≤ (boost (-p) z).t := by
  have h1 : ‖z.x - 0‖ ≤ z.t - 0 := hz
  rw [sub_zero, sub_zero] at h1
  have h0 : 0 ≤ z.t := (norm_nonneg _).trans h1
  have h2 := norm_lt_lf p
  have h3 := lf_sq p
  have h4 := one_le_lf p
  have h5 := (abs_le.1 (abs_real_inner_le_norm (-p) z.x)).1
  rw [norm_neg] at h5
  rw [boost_apply, boostL_t, lf_neg]
  have h6 : ‖p‖ * ‖z.x‖ ≤ ‖p‖ * z.t := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have h7 : 1 / (2 * lf p) ≤ lf p - ‖p‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg p]
  have h8 := mul_le_mul_of_nonneg_right h7 h0
  rw [div_eq_mul_one_div, mul_comm]
  linarith

lemma norm_of_nonneg' {z : Mink d} (hz : 0 ≤ z) : ‖z‖ = z.t := by
  have h1 : ‖z.x - 0‖ ≤ z.t - 0 := hz
  rw [sub_zero, sub_zero] at h1
  have h0 : 0 ≤ z.t := (norm_nonneg _).trans h1
  have : ‖z‖ = max ‖z.t‖ ‖z.x‖ := rfl
  rw [this, Real.norm_of_nonneg h0, max_eq_left h1]

/-- Comparable points of two different cubes with margins are separated in time. -/
lemma cube_sep {α ρ : ℝ} (hα : 0 < α) (g : Mink d) {j k : Idx d} (hjk : j ≠ k) {z z' : Mink d}
    (hz : z - (tile α α j + g) ∈ shrunk α ρ) (hz' : z' - (tile α α k + g) ∈ shrunk α ρ)
    (h : z ≤ z') : ρ ≤ z'.t - z.t := by
  have key : ∀ (a b : ℤ) (s y y' o : ℝ), a ≠ b → y - (a * α + s) ∈ Ioo (o + ρ) (o + α - ρ) →
      y' - (b * α + s) ∈ Ioo (o + ρ) (o + α - ρ) → 2 * ρ ≤ |y' - y| := by
    intro a b s y y' o hab h1 h2
    rcases lt_or_gt_of_ne hab with h3 | h3
    · have h4 : (a : ℝ) + 1 ≤ b := by exact_mod_cast h3
      have := le_abs_self (y' - y)
      nlinarith [h1.2, h2.1]
    · have h4 : (b : ℝ) + 1 ≤ a := by exact_mod_cast h3
      have := neg_abs_le (y' - y)
      nlinarith [h1.1, h2.2]
  have h0 : ‖z'.x - z.x‖ ≤ z'.t - z.t := h
  have h00 := (norm_nonneg _).trans h0
  have hfin : 2 * ρ ≤ z'.t - z.t := by
    by_cases h1 : j.1 = k.1
    · have h2 : ∃ i, j.2 i ≠ k.2 i := by
        by_contra hne; push Not at hne
        exact hjk (Prod.ext h1 (funext hne))
      obtain ⟨i, hi⟩ := h2
      have h3 := key _ _ (g.x i) (z.x i) (z'.x i) (-(α / 2)) hi
        (by have := hz.2 i; exact ⟨this.1, this.2.trans_eq (by ring)⟩)
        (by have := hz'.2 i; exact ⟨this.1, this.2.trans_eq (by ring)⟩)
      exact h3.trans ((abs_apply_le (z'.x - z.x) i).trans h0)
    · have h3 := key _ _ g.t z.t z'.t 0 h1
        (by have := hz.1; exact ⟨by rw [zero_add]; exact this.1, by rw [zero_add]; exact this.2⟩)
        (by have := hz'.1; exact ⟨by rw [zero_add]; exact this.1, by rw [zero_add]; exact this.2⟩)
      rwa [abs_of_nonneg h00] at h3
  by_cases hρ : 0 ≤ ρ
  · linarith
  · linarith

variable {U : Mink d → ℝ} {μ : Measure (Mink d)} {A N : Set (Mink d)} {ϱ σ : Mink d → ℝ}
    {p : Mink d → EuclideanSpace ℝ (Fin d)} {R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ}

/-- `U` increases between comparable points separated in time. -/
lemma Nice.incr_ge (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (hU : Monotone U) {α ρ P : ℝ}
    (hR : (d + 2) * α ≤ R) (hρ : 0 < ρ) (hρα : ρ ≤ α) (hP : ∀ c ∈ N, lf (p c) ≤ P) {c z z' : Mink d}
    (hc : c ∈ N) (hz : z ∈ boxAt α c) (h : z ≤ z') (ht : ρ ≤ z'.t - z.t) :
    σ₀ * (ρ / (2 * P)) - 2 * κ ≤ U z' - U z := by
  have hs : 0 < z'.t - z.t := hρ.trans_le ht
  set s := ρ / (z'.t - z.t)
  have hs0 : 0 < s := div_pos hρ hs
  have hs1 : s ≤ 1 := (div_le_one hs).2 ht
  have h0 : ‖z'.x - z.x‖ ≤ z'.t - z.t := h
  let ζ : Mink d := s • (z' - z)
  have hζt : ζ.t = ρ := by change s * (z'.t - z.t) = ρ; exact div_mul_cancel₀ _ hs.ne'
  have hζ0 : 0 ≤ ζ := by
    change ‖s • (z'.x - z.x) - 0‖ ≤ s * (z'.t - z.t) - 0
    rw [sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_mul_of_nonneg_left h0 hs0.le
  have hζz : z + ζ ≤ z' := by
    change ‖z'.x - (z.x + s • (z'.x - z.x))‖ ≤ z'.t - (z.t + s * (z'.t - z.t))
    rw [show z'.x - (z.x + s • (z'.x - z.x)) = (1 - s) • (z'.x - z.x) by module, norm_smul,
      Real.norm_of_nonneg (by linarith)]
    have := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - s)
    linarith
  have h1 := hU hζz
  have h2 := (abs_le.1 (hN.incr hc hz hR (h := ζ) (by rw [norm_of_nonneg' hζ0, hζt]; exact hρα))).1
  have h3 := boost_t_ge (p c) hζ0
  rw [hζt] at h3
  have h4 := one_le_lf (p c)
  have h5 : ρ / (2 * P) ≤ (boost (-(p c)) ζ).t := by
    refine le_trans ?_ h3
    have := hP c hc
    gcongr
  have h6 := hN.σ_ge c hc
  have h7 : 0 ≤ ρ / (2 * P) := div_nonneg hρ.le (by linarith [hP c hc])
  have h8 := mul_le_mul h6 h5 h7 (hN.σ₀_pos.le.trans h6)
  linarith

lemma boost_frame_sub (q : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z c : Mink d) :
    (boost (-p) (frame q p z - c)).t = dil d q * z.t - (boost (-p) c).t := by
  rw [map_sub, t_sub, frame_eq, map_smul, boost_neg_boost, t_smul]

lemma mul_dil_pos (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) {T : ℝ} (hT : 0 < T) {c : Mink d}
    (hc : c ∈ N) : 0 < σ c * (dil d ((1 + η) * ϱ c) * T) := by
  have h1 := hN.σ₀_pos.trans_le (hN.σ_ge c hc)
  have h2 := hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc)
  have h3 := hN.η_nonneg
  have h4 : 0 < (1 + η) * ϱ c := by positivity
  exact mul_pos h1 (mul_pos (dil_pos h4) hT)

lemma Nice.dens_pos (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) {c : Mink d} (hc : c ∈ N) :
    0 < (1 + η) * ϱ c :=
  mul_pos (by linarith [hN.η_nonneg]) (hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc))

lemma affine_aux {T : ℝ} (hT : T ≠ 0) (u s D t B : ℝ) :
    u + s * (D * t - B) = u - s * B + s * (D * T) * (t / T) := by field_simp; ring

lemma affine_full {T : ℝ} (hT : T ≠ 0) (u s q : ℝ) (p : EuclideanSpace ℝ (Fin d)) (z c : Mink d) :
    u + s * (boost (-p) (frame q p z - c)).t =
      u - s * (boost (-p) c).t + s * (dil d q * T) * (z.t / T) := by
  rw [boost_frame_sub]
  exact affine_aux hT _ _ _ _ _

/-- A family given by the points `c j`, the rest frames there, and lengths `s j` of gradients. -/
noncomputable def mkFamily {J : Type*} {T ℓ : ℝ} (hT : 0 < T) (Q : J → Set (Mink d)) (q : J → ℝ)
    (p : J → EuclideanSpace ℝ (Fin d)) (c : J → Mink d) (s u : J → ℝ)
    (hQ : ∀ j, MeasurableSet (Q j)) (hd : ∀ i j, i ≠ j → Disjoint (Q i) (Q j)) (hq : ∀ j, 0 < q j)
    (hw : ∀ j, 0 < s j * (dil d (q j) * T)) (hw1 : ∀ j, s j * (dil d (q j) * T) ≤ 1)
    (hc : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ z' ∈ Q j, z ≤ z' →
      u i + s i * (boost (-(p i)) (z - c i)).t + s i * (dil d (q i) * T) ≤
        u j + s j * (boost (-(p j)) (z' - c j)).t - s j * (dil d (q j) * T)) : Family J d T ℓ where
  Q := Q
  ϱ := q
  p := p
  F := fun j z => u j + s j * (boost (-(p j)) (z - c j)).t
  a := fun j => u j - s j * (boost (-(p j)) (c j)).t
  w := fun j => s j * (dil d (q j) * T)
  meas := hQ
  disj := hd
  ϱ_pos := hq
  w_pos := hw
  w_le := hw1
  affine := fun j z => affine_full hT.ne' (u j) (s j) (q j) (p j) z (c j)
  cross := hc

/-- The region of the good cubes. -/
noncomputable def goodSet (α : ℝ) (g : Mink d) (J : Finset (Idx d)) : Set (Mink d) :=
  ⋃ j ∈ J, boxAt α (tile α α j + g)

lemma measurableSet_shrunk (α ρ : ℝ) : MeasurableSet (shrunk α ρ : Set (Mink d)) := by
  have e1 : (shrunk α ρ : Set (Mink d)) = (fun z : Mink d => z.t) ⁻¹' Ioo ρ (α - ρ) ∩
      ⋂ i, (fun z : Mink d => z.x i) ⁻¹' Ioo (-(α / 2) + ρ) (α / 2 - ρ) := by
    ext z; simp [shrunk]
  rw [e1]
  exact (continuous_t.measurable measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => (continuous_x_apply i).measurable measurableSet_Ioo)

/-- The shrunk cube at `c`. -/
def coreAt (α ρ : ℝ) (c : Mink d) : Set (Mink d) := {z | z - c ∈ shrunk α ρ}

lemma measurableSet_coreAt (α ρ : ℝ) (c : Mink d) : MeasurableSet (coreAt α ρ c) :=
  (measurable_sub_const c) (measurableSet_shrunk α ρ)

lemma coreAt_subset {α ρ : ℝ} (hρ : 0 ≤ ρ) (c : Mink d) : coreAt α ρ c ⊆ boxAt α c := fun z hz => by
  change z - c ∈ box α α; rw [← shrunk_zero]; exact shrunk_anti hρ hz

lemma coreAt_disjoint {α ρ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (g : Mink d) {i j : Idx d} (h : i ≠ j) :
    Disjoint (coreAt α ρ (tile α α i + g)) (coreAt α ρ (tile α α j + g)) :=
  (boxAt_disjoint hα g h).mono (coreAt_subset hρ _) (coreAt_subset hρ _)

lemma Nice.affine_near (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) {α : ℝ} (hα : 0 < α)
    (hR : (d + 2) * α ≤ R) {c z : Mink d} (hc : c ∈ N) (hz : z ∈ boxAt α c) :
    |U z - (U c + σ c * (boost (-(p c)) (z - c)).t)| ≤ κ := by
  have := hN.taylor c hc (z - c) ((norm_le_of_mem_box hz).trans (by linarith))
  rwa [add_sub_cancel, sub_sub] at this

lemma Nice.cross_aux (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (hU : Monotone U)
    {α ρ P w₁ v v' : ℝ} (a : ℝ) (hα : 0 < α) (hR : (d + 2) * α ≤ R) (hρ : 0 < ρ) (hρα : ρ ≤ α)
    (hP : ∀ c ∈ N, lf (p c) ≤ P) (hv : v ≤ w₁) (hv' : v' ≤ w₁)
    (hsep : 4 * κ + 2 * w₁ ≤ σ₀ * (ρ / (2 * P)))
    (g : Mink d) {i j : Idx d} (hij : i ≠ j) (hi : tile α α i + g ∈ N) (hj : tile α α j + g ∈ N)
    {z z' : Mink d} (hz : z ∈ coreAt α ρ (tile α α i + g)) (hz' : z' ∈ coreAt α ρ (tile α α j + g))
    (h : z ≤ z') :
    U (tile α α i + g) - a + σ (tile α α i + g) *
        (boost (-(p (tile α α i + g))) (z - (tile α α i + g))).t + v ≤
      U (tile α α j + g) - a + σ (tile α α j + g) *
        (boost (-(p (tile α α j + g))) (z' - (tile α α j + g))).t - v' := by
  have h1 := cube_sep hα g hij hz hz' h
  have h2 := hN.incr_ge hU hR hρ hρα hP hi (coreAt_subset hρ.le _ hz) h h1
  have t1 := (abs_le.1 (hN.affine_near hα hR hi (coreAt_subset hρ.le _ hz))).1
  have t2 := (abs_le.1 (hN.affine_near hα hR hj (coreAt_subset hρ.le _ hz'))).2
  linarith

set_option maxHeartbeats 2000000 in
/-- The data for the lower bound, with the good cubes. -/
noncomputable def goodFamily (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (hU : Monotone U)
    {α ρ P T ℓ w₁ : ℝ} (a : ℝ) (hα : 0 < α) (hR : (d + 2) * α ≤ R) (hρ : 0 < ρ) (hρα : ρ ≤ α)
    (hP : ∀ c ∈ N, lf (p c) ≤ P) (hT : 0 < T) (hw₁ : w₁ ≤ 1)
    (hw : ∀ c ∈ N, σ c * (dil d ((1 + η) * ϱ c) * T) ≤ w₁)
    (hsep : 4 * κ + 2 * w₁ ≤ σ₀ * (ρ / (2 * P)))
    (g : Mink d) (J : Finset (Idx d)) (hJ : ∀ j ∈ J, tile α α j + g ∈ N) : Family J d T ℓ :=
  mkFamily hT (fun j : J => coreAt α ρ (tile α α j + g))
    (fun j => (1 + η) * ϱ (tile α α j + g)) (fun j => p (tile α α j + g)) (fun j => tile α α j + g)
    (fun j => σ (tile α α j + g)) (fun j => U (tile α α j + g) - a)
    (fun _ => measurableSet_coreAt _ _ _)
    (by
      intro i j hij
      have hij' : (i : Idx d) ≠ j := fun h => hij (Subtype.ext h)
      exact coreAt_disjoint hα hρ.le g hij')
    (by intro j; exact hN.dens_pos (hJ j j.2))
    (by intro j; exact mul_dil_pos hN hT (hJ j j.2))
    (by
      intro j
      have h1 := hw (tile α α j + g) (hJ j j.2)
      beta_reduce
      exact h1.trans hw₁)
    (by
      intro i j hij z hz z' hz' h
      have hij' : (i : Idx d) ≠ j := fun h => hij (Subtype.ext h)
      have h1 := hw (tile α α i + g) (hJ i i.2)
      have h2 := hw (tile α α j + g) (hJ j j.2)
      have h3 := hN.cross_aux hU a hα hR hρ hρα hP h1 h2 hsep g hij' (hJ i i.2) (hJ j j.2) hz hz' h
      beta_reduce
      exact h3)

lemma log_dil_sub {η q : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) (hq : 0 < q) :
    Real.log (dil d ((1 - η) * q)) - Real.log (dil d ((1 + η) * q)) ≤ 4 * η := by
  have a1 : 0 < 1 - η := by linarith
  have a2 : 0 < 1 + η := by linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [dil, dil, Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_mul a1.ne' hq.ne', Real.log_mul a2.ne' hq.ne']
  have h2 : Real.log (1 + η) ≤ η := by have := Real.log_le_sub_one_of_pos a2; linarith
  have h3 : -(2 * η) ≤ Real.log (1 - η) := by
    have h4 := Real.log_le_sub_one_of_pos (inv_pos.2 a1)
    rw [Real.log_inv] at h4
    have h5 : (1 - η)⁻¹ - 1 ≤ 2 * η := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ a1]; nlinarith
    linarith
  have h6 : 0 ≤ Real.log (1 + η) - Real.log (1 - η) := by
    have := Real.log_le_log a1 (by linarith : 1 - η ≤ 1 + η); linarith
  have h7 : (1 : ℝ) / (d + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h8 := mul_le_of_le_one_left h6 h7
  have e1 : -(1 : ℝ) / (d + 1) * (Real.log (1 - η) + Real.log q) -
      -(1 : ℝ) / (d + 1) * (Real.log (1 + η) + Real.log q) =
      1 / (d + 1) * (Real.log (1 + η) - Real.log (1 - η)) := by ring
  rw [e1]; linarith

/-- The arithmetic of one cube. -/
lemma cube_arith {K E q η ε₂ I V l l' L D x ϱ₁ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hq : 0 < q)
    (hqϱ : q ≤ ϱ₁) (hK : 0 < K) (hI : 0 ≤ I) (hIV : I ≤ V) (hV : (1 - ε₂) * V ≤ I) (hL : 0 ≤ L)
    (hl : l - l' ≤ 4 * η) (hl' : -L ≤ l' + E / K) (hx : 0 ≤ x) (hε : 0 ≤ ε₂) :
    (1 - η) * q * I * (K * (l + x) + E) + K * D ≤
      (1 + η) * q * V * (K * l' + E) + K * (D + ϱ₁ * V * (4 * η + (2 * η + ε₂) * L + x)) := by
  have hV0 := hI.trans hIV
  have hE : E = K * (E / K) := by field_simp
  set y := E / K
  rw [hE]
  have key : (1 - η) * q * I * (l + x + y) ≤ (1 + η) * q * V * (l' + y) +
      ϱ₁ * V * (4 * η + (2 * η + ε₂) * L + x) := by
    have h1 : 0 ≤ (1 - η) * q * I := mul_nonneg (mul_nonneg (by linarith) hq.le) hI
    have h2 : (1 - η) * q * I ≤ q * V := by
      have : (1 - η) * I ≤ V := by nlinarith
      calc (1 - η) * q * I = q * ((1 - η) * I) := by ring
        _ ≤ q * V := mul_le_mul_of_nonneg_left this hq.le
    have h3 : 0 ≤ (1 + η) * V - (1 - η) * I := by nlinarith
    have h4 : (1 + η) * V - (1 - η) * I ≤ (2 * η + ε₂) * V := by
      have h5 := mul_le_mul_of_nonneg_left hV (by linarith : 0 ≤ 1 - η)
      nlinarith [mul_nonneg hε hV0, mul_nonneg hη (mul_nonneg hε hV0)]
    have h5 : (1 - η) * q * I * (l - l' + x) ≤ q * V * (4 * η + x) := by
      by_cases hn : 0 ≤ l - l' + x
      · exact mul_le_mul h2 (by linarith) hn (by positivity)
      · push Not at hn
        exact (mul_nonpos_of_nonneg_of_nonpos h1 hn.le).trans (by positivity)
    have h6 : q * (((1 + η) * V - (1 - η) * I) * -(l' + y)) ≤ q * ((2 * η + ε₂) * V * L) := by
      refine mul_le_mul_of_nonneg_left ?_ hq.le
      exact (mul_le_mul_of_nonneg_left (by linarith : -(l' + y) ≤ L) h3).trans
        (mul_le_mul_of_nonneg_right h4 hL)
    have h7 : q * V * (4 * η + (2 * η + ε₂) * L + x) ≤ ϱ₁ * V * (4 * η + (2 * η + ε₂) * L + x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqϱ hV0) (by positivity)
    nlinarith
  have := mul_le_mul_of_nonneg_left key hK.le
  nlinarith

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Pr : Measure Ω}
  {Pr' : Measure Ω'} [IsProbabilityMeasure Pr] [IsProbabilityMeasure Pr']
  {X : Ω → Set (Mink d)} {P' : Ω' → Set (Mink d)}

/-- **The upper bound on the good cubes.** -/
lemma mean_goodSet_le (b : Bounds (Mink d) m) (hl : Measurable b.lo) (hh : Measurable b.hi)
    (hX : IsPoissonProcess μ Pr X) {α : ℝ} (hα : 0 < α) (g : Mink d) (J : Finset (Idx d))
    (hf : ∀ j ∈ J, μ (boxAt α (tile α α j + g)) < ∞) :
    ∫ ω, b.logVol (X ω ∩ goodSet α g J) ∂Pr ≤
      ∑ j ∈ J, ∫ ω, b.logVol (X ω ∩ boxAt α (tile α α j + g)) ∂Pr := by
  have hF := b.lawF Mink.measurableSet_le' hl hh
  have hi : ∀ j ∈ J, Integrable (fun ω => b.logVol (X ω ∩ boxAt α (tile α α j + g))) Pr :=
    fun j hj => b.integrable_logVol hF hX (measurableSet_boxAt _ _) (hf j hj)
  have hGm : MeasurableSet (goodSet α g J) :=
    Finset.measurableSet_biUnion J fun j _ => measurableSet_boxAt _ _
  have hGf : μ (goodSet α g J) < ∞ :=
    (measure_biUnion_finset_le J _).trans_lt (ENNReal.sum_lt_top.2 hf)
  rw [← integral_finsetSum J hi]
  refine integral_mono_ae (b.integrable_logVol hF hX hGm hGf) (integrable_finsetSum J hi) ?_
  filter_upwards [hX.ae_finite hGm hGf] with ω hω
  refine (b.logVol_le_sum J (fun j => boxAt α (tile α α j + g))
    (fun j _ k _ hjk => boxAt_disjoint hα g hjk) hω).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j hj => ?_
  change b.logVol _ = b.logVol _
  have h1 : boxAt α (tile α α j + g) ⊆ goodSet α g J :=
    subset_biUnion_of_mem (u := fun j => boxAt α (tile α α j + g)) hj
  rw [inter_assoc, inter_eq_right.2 h1]

/-- The lower bound for a family of cubes `coreAt α ρ (c j)`. -/
lemma Family.lower_cubes {J : Type*} [Fintype J] {T ℓ : ℝ} (𝒻 : Family J d T ℓ) (hT : 0 < T)
    (hℓ : 0 < ℓ) {α ρ r a ω w₁ : ℝ} (hα : 0 < α) (hρ : 0 ≤ ρ) (c : J → Mink d)
    (hQ : ∀ j, 𝒻.Q j = coreAt α ρ (c j))
    (hF : ∀ j, ∀ z ∈ boxAt α (c j), |U z - a - 𝒻.F j z| ≤ κ)
    (hwj : ∀ j, 𝒻.w j ≤ w₁) (hJA : ∀ j, boxAt α (c j) ⊆ A)
    (b' : Bounds (Mink d) m') (hl' : Measurable b'.lo) (hh' : Measurable b'.hi)
    (hlo : ∀ z ∈ A, (b'.lo z : ℝ) / m' ≤ U z - a - ω / 4)
    (hhi : ∀ z ∈ A, U z - a + ω / 4 ≤ (b'.hi z : ℝ) / m') (hκ : κ + w₁ ≤ ω / 4)
    (hX : IsPoissonProcess μ Pr X) (hP' : IsPoissonProcess volume Pr' P')
    (hμ : ∀ j, ∀ S ⊆ boxAt α (c j), MeasurableSet S → μ S ≤ ENNReal.ofReal (𝒻.ϱ j) * volume S)
    (hr : ∀ j, ∀ z ∈ box T ℓ, ‖frame (𝒻.ϱ j) (𝒻.p j) z‖ ≤ r) (hrρ : 2 * r ≤ ρ) :
    ∑ j, 𝒻.ϱ j * α ^ (d + 1) * ((T * ℓ ^ d) * Real.log (𝒻.w j) +
          ∫ ω, Real.log (Z (P' ω ∩ box T ℓ)) ∂Pr') ≤
      (T * ℓ ^ d) * ∫ ω, b'.logVol (X ω ∩ 𝒻.kept) ∂Pr := by
  have hp : 0 < α ^ (d + 1) := by positivity
  have hcore : ∀ j, 𝒻.Q j ⊆ boxAt α (c j) := fun j => by rw [hQ]; exact coreAt_subset hρ _
  refine 𝒻.lower_mean (Pr := Pr) (Pr' := Pr') (μ := μ) (X := X) (P := P') hT hℓ b' hl' hh'
    (fun j z hz => ?_) (fun j z hz => ?_) hX hP' (fun j S hS hSm => hμ j S (hS.trans (hcore j)) hSm)
    (fun j => ?_) (fun _ => α ^ (d + 1)) (fun _ => hp.le) (fun j => ?_)
  · have h1 := (abs_le.1 (hF j z (hcore j hz))).2
    have h2 := hlo z (hJA j (hcore j hz))
    have := hwj j
    linarith
  · have h1 := (abs_le.1 (hF j z (hcore j hz))).1
    have h2 := hhi z (hJA j (hcore j hz))
    have := hwj j
    linarith
  · exact (measure_mono (hcore j)).trans_lt (by rw [volume_boxAt hα]; exact ENNReal.ofReal_lt_top)
  · rw [← volume_boxAt hα (c j)]
    refine measure_mono (iUnion₂_subset fun k hk => ?_)
    obtain ⟨y, hy, hyQ⟩ := hk
    rintro z hz
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hy
    rw [hQ] at hyQ
    have e1 : frame (𝒻.ϱ j) (𝒻.p j) (shiftBy (tile T ℓ k) u) - c j =
        (frame (𝒻.ϱ j) (𝒻.p j) (shiftBy (tile T ℓ k) v) - c j) +
          (frame (𝒻.ϱ j) (𝒻.p j) u - frame (𝒻.ϱ j) (𝒻.p j) v) := by
      rw [shiftBy_apply, shiftBy_apply, frame_add, frame_add]; abel
    change _ - _ ∈ box α α
    rw [e1]
    exact shrunk_add hyQ ((norm_sub_le _ _).trans
      ((add_le_add (hr j u hu) (hr j v hv)).trans (by linarith)))

set_option maxHeartbeats 1000000 in
/-- **The lower bound on the points that are kept.** -/
lemma Nice.mean_kept_ge (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (hU : Monotone U)
    {α ρ P T ℓ w₁ r : ℝ} (a ω : ℝ) (hα : 0 < α) (hR : (d + 2) * α ≤ R) (hρ : 0 < ρ) (hρα : ρ ≤ α)
    (hP : ∀ c ∈ N, lf (p c) ≤ P) (hT : 0 < T) (hℓ : 0 < ℓ) (hw₁ : w₁ ≤ 1)
    (hw : ∀ c ∈ N, σ c * (dil d ((1 + η) * ϱ c) * T) ≤ w₁)
    (hsep : 4 * κ + 2 * w₁ ≤ σ₀ * (ρ / (2 * P)))
    (g : Mink d) (J : Finset (Idx d)) (hJ : ∀ j ∈ J, tile α α j + g ∈ N)
    (hJA : ∀ j ∈ J, boxAt α (tile α α j + g) ⊆ A)
    (b' : Bounds (Mink d) m') (hl' : Measurable b'.lo) (hh' : Measurable b'.hi)
    (hlo : ∀ z ∈ A, (b'.lo z : ℝ) / m' ≤ U z - a - ω / 4)
    (hhi : ∀ z ∈ A, U z - a + ω / 4 ≤ (b'.hi z : ℝ) / m') (hκ : κ + w₁ ≤ ω / 4)
    (hX : IsPoissonProcess μ Pr X) (hP' : IsPoissonProcess volume Pr' P')
    (hr : ∀ c ∈ N, ∀ z ∈ box T ℓ, ‖frame ((1 + η) * ϱ c) (p c) z‖ ≤ r) (hrρ : 2 * r ≤ ρ) :
    ∑ j ∈ J, (1 + η) * ϱ (tile α α j + g) * α ^ (d + 1) * ((T * ℓ ^ d) *
        Real.log (σ (tile α α j + g) * (dil d ((1 + η) * ϱ (tile α α j + g)) * T)) +
          ∫ ω, Real.log (Z (P' ω ∩ box T ℓ)) ∂Pr') ≤
      (T * ℓ ^ d) * ∫ ω, b'.logVol
        (X ω ∩ (goodFamily (ℓ := ℓ) hN hU a hα hR hρ hρα hP hT hw₁ hw hsep g J hJ).kept) ∂Pr := by
  set 𝒻 := goodFamily (ℓ := ℓ) hN hU a hα hR hρ hρα hP hT hw₁ hw hsep g J hJ
  have hball : ∀ c : Mink d, boxAt α c ⊆ Metric.closedBall c R := fun c z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_of_mem_box hz).trans (by linarith)
  have q1 : ∀ j : J, 𝒻.Q j = coreAt α ρ (tile α α j + g) := fun _ => rfl
  have q2 : ∀ j : J, 𝒻.ϱ j = (1 + η) * ϱ (tile α α j + g) := fun _ => rfl
  have q3 : ∀ j : J, 𝒻.p j = p (tile α α j + g) := fun _ => rfl
  have q4 : ∀ j : J, 𝒻.w j =
      σ (tile α α j + g) * (dil d ((1 + η) * ϱ (tile α α j + g)) * T) := fun _ => rfl
  have q5 : ∀ (j : J) z, 𝒻.F j z = U (tile α α j + g) - a + σ (tile α α j + g) *
        (boost (-(p (tile α α j + g))) (z - (tile α α j + g))).t := fun _ _ => rfl
  clear_value 𝒻
  have r1 : ∀ j : J, ∀ z ∈ boxAt α (tile α α (j : Idx d) + g), |U z - a - 𝒻.F j z| ≤ κ := by
    intro j z hz
    have h1 := hN.affine_near hα hR (hJ j j.2) hz
    rw [q5, show ∀ x y v : ℝ, x - a - (y - a + v) = x - (y + v) from fun x y v => by ring]
    exact h1
  have r2 : ∀ j : J, 𝒻.w j ≤ w₁ := by intro j; rw [q4]; exact hw _ (hJ j j.2)
  have r3 : ∀ j : J, ∀ S ⊆ boxAt α (tile α α (j : Idx d) + g), MeasurableSet S →
      μ S ≤ ENNReal.ofReal (𝒻.ϱ j) * volume S := by
    intro j S hS hSm
    rw [q2]; exact hN.dens_le _ (hJ j j.2) S (hS.trans (hball _)) hSm
  have r4 : ∀ j : J, ∀ z ∈ box T ℓ, ‖frame (𝒻.ϱ j) (𝒻.p j) z‖ ≤ r := by
    intro j; rw [q2, q3]; exact hr _ (hJ j j.2)
  have h := 𝒻.lower_cubes (Pr := Pr) (Pr' := Pr') hT hℓ hα hρ.le (fun j : J => tile α α (j : Idx d) + g)
    q1 r1 r2 (fun j => hJA j j.2) b' hl' hh' hlo hhi hκ hX hP' r3 r4 hrρ
  simp only [q2, q4] at h
  rw [← Finset.sum_coe_sort J]
  exact h

end UniverseBirth
