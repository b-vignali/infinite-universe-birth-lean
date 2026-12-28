/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.OneStep.Gain

/-!
# The sum over the cubes of a well placed grid
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

lemma boxAt_disjoint {α : ℝ} (hα : 0 < α) (g : Mink d) {j k : Idx d} (hjk : j ≠ k) :
    Disjoint (boxAt α (tile α α j + g)) (boxAt α (tile α α k + g)) :=
  (disjoint_tiles hα hα g hjk).mono (fun z h => by
    change z - _ ∈ halfBox α α; exact box_subset_halfBox α α h) fun z h => by
    change z - _ ∈ halfBox α α; exact box_subset_halfBox α α h

/-- A bounded set meets finitely many cubes. -/
lemma exists_finset {α : ℝ} (hα : 0 < α) {N : Set (Mink d)} (hN : Bornology.IsBounded N) :
    ∃ K : Finset (Idx d), ∀ k, ∀ c ∈ (halfBox α α : Set (Mink d)), tile α α k + c ∈ N → k ∈ K := by
  obtain ⟨r, hr⟩ := hN.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (r / α + 1)
  let S : Set (Idx d) := {k | |k.1| ≤ n ∧ ∀ i, |k.2 i| ≤ n}
  have hS : S.Finite := by
    refine ((finite_Icc (-(n : ℤ)) n).prod (Set.Finite.pi' fun _ : Fin d => finite_Icc (-(n : ℤ)) n)).subset ?_
    rintro ⟨a, f⟩ ⟨h1, h2⟩
    exact ⟨abs_le.1 h1, fun i => abs_le.1 (h2 i)⟩
  refine ⟨hS.toFinset, fun k c hc hk => (hS.mem_toFinset).2 ?_⟩
  have h1 : ‖tile α α k + c‖ ≤ r := by simpa using hr hk
  have key : ∀ (q : ℤ) (y : ℝ), |y| ≤ α → |q * α + y| ≤ r → |q| ≤ n := by
    intro q y hy hq
    have h2 : |(q : ℝ) * α| ≤ r + α := by
      have := abs_sub (q * α + y) y
      rw [add_sub_cancel_right] at this; linarith
    rw [abs_mul, abs_of_pos hα] at h2
    have h3 : |(q : ℝ)| ≤ r / α + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hα]; linarith
    have h4 : |(q : ℝ)| < n := h3.trans_lt hn
    exact_mod_cast h4.le
  refine ⟨key k.1 c.t (abs_le.2 ⟨by linarith [hc.1.1], hc.1.2.le⟩) ?_, fun i => key (k.2 i) (c.x i)
    (abs_le.2 ⟨by linarith [(hc.2 i).1], by linarith [(hc.2 i).2]⟩) ?_⟩
  · exact (norm_fst_le (tile α α k + c : ℝ × EuclideanSpace ℝ (Fin d))).trans h1
  · exact (abs_apply_le (tile α α k + c).x i).trans
      ((norm_snd_le (tile α α k + c : ℝ × EuclideanSpace ℝ (Fin d))).trans h1)

lemma sum_volume_le {α : ℝ} (hα : 0 < α) (g : Mink d) (J : Finset (Idx d)) {E : Set (Mink d)}
    (hE : MeasurableSet E) (hEf : volume E ≠ ∞) :
    ∑ j ∈ J, (volume (boxAt α (tile α α j + g) ∩ E)).toReal ≤ (volume E).toReal := by
  rw [← ENNReal.toReal_sum fun j _ => ne_top_of_le_ne_top hEf (measure_mono inter_subset_right),
    ← measure_biUnion_finset (fun j _ k _ hjk =>
      (boxAt_disjoint hα g hjk).mono inter_subset_left inter_subset_left)
      fun j _ => (measurableSet_boxAt α _).inter hE]
  exact ENNReal.toReal_mono hEf (measure_mono (iUnion₂_subset fun j _ => inter_subset_right))

/-- The increment of `U` in one box. -/
noncomputable def wid (d : ℕ) (T η : ℝ) (ϱ σ : Mink d → ℝ) (c : Mink d) : ℝ :=
  σ c * (dil d ((1 - η) * ϱ c) * T)

/-- The displacement of one box. -/
noncomputable def lif (T η : ℝ) (ϱ : Mink d → ℝ) (p : Mink d → EuclideanSpace ℝ (Fin d))
    (c : Mink d) : Mink d := lift T ((1 - η) * ϱ c) (p c)

/-- The excess of the labels in one cube. -/
noncomputable def excess (b : Bounds (Mink d) m) (χ : Mink d → ℝ) (h : Mink d) (w : ℝ) (c : Mink d) :
    ℝ := (∫ v, χ (v - c) * (((b.hi (v + h) : ℝ) - b.lo v) / m)) - w * ∫ v, χ v

lemma time_nonneg {s : ℝ} (hs : 0 ≤ s) : (0 : Mink d) ≤ time s := by
  change ‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ ≤ s - 0
  simpa using hs

lemma lift_nonneg {T ϱ : ℝ} (hT : 0 ≤ T) (hϱ : 0 < ϱ) (p : EuclideanSpace ℝ (Fin d)) :
    (0 : Mink d) ≤ lift T ϱ p := by
  have h2 := (frame_le_iff hϱ p).2 (time_nonneg (d := d) hT)
  rwa [show frame ϱ p (0 : Mink d) = 0 by rw [frame_eq, map_zero, smul_zero]] at h2

lemma measurable_lif {T η : ℝ} {ϱ : Mink d → ℝ} {p : Mink d → EuclideanSpace ℝ (Fin d)}
    (hϱ : Measurable ϱ) (hp : Measurable p) : Measurable (lif T η ϱ p) := by
  have h1 : lif T η ϱ p = fun c => dil d ((1 - η) * ϱ c) • boost (p c) (time T) := by
    funext c; rw [lif, lift, frame_eq]
  have h2 : Measurable fun c => dil d ((1 - η) * ϱ c) := (hϱ.const_mul _).pow_const _
  have h3 : Continuous fun q : EuclideanSpace ℝ (Fin d) => boost q (time T) := by
    have h4 : Continuous fun q : EuclideanSpace ℝ (Fin d) => lf q := by
      unfold lf; fun_prop
    have e1 : ∀ q : EuclideanSpace ℝ (Fin d), boost q (time T) = ((lf q * T, T • q) : Mink d) := by
      intro q
      refine Mink.ext ?_ ?_
      · rw [boost_apply, boostL_t]; change lf q * T + inner ℝ q 0 = lf q * T; simp
      · rw [boost_apply, boostL_x]
        change 0 + (T + inner ℝ q 0 / (lf q + 1)) • q = T • q; simp
    simp only [e1]
    exact (h4.mul continuous_const).prodMk (continuous_const_smul T)
  rw [h1]
  exact h2.smul (h3.measurable.comp hp)

variable {U : Mink d → ℝ} {μ : Measure (Mink d)} {A N : Set (Mink d)} {ϱ σ : Mink d → ℝ}
    {p : Mink d → EuclideanSpace ℝ (Fin d)} {R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ}

/-- **The sum over the good cubes of a well placed grid.** -/
theorem Nice.sum_le (hN : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (b : Bounds (Mink d) m)
    {𝒯 : Set (Mink d)} {e ω α δ B T ε₁ k r w₀ γ S τ : ℝ} {χ : Mink d → ℝ}
    {χ' : Mink d → Mink d →L[ℝ] ℝ}
    (hχ : Template α δ B χ χ') (hUm : Measurable U) (h𝒯m : MeasurableSet 𝒯)
    (h𝒯 : IsUpperSet 𝒯) (hl : Measurable b.lo)
    (hh : Measurable b.hi) (hU1 : ∀ v ∉ 𝒯, U v ≤ 1)
    (hA : ∀ v ∉ 𝒯, ε₁ < U v → v ∈ A) (hAm : MeasurableSet A) (hk0 : 0 ≤ k)
    (hk : ∀ z ∈ N, b.hi z ≤ b.lo (z + time k) + 1) (hk' : ∀ z ∈ N, z ∈ 𝒯 → m ≤ b.lo (z + time k) + 1)
    (he0 : 0 ≤ ε₁) (hω : 0 < ω) (he : ε₁ + ω ≤ e) (hm : 1 / (m : ℝ) ≤ ω / 2)
    (hosc : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ R → |U (c + z) - U c| ≤ ω / 4)
    (hR : (2 * d + 3) * α ≤ R) (hT : 0 < T) (hrδ : r ≤ δ) (hrα : r ≤ α)
    (hr : ∀ c ∈ N, ‖lif T η ϱ p c‖ ≤ r) (hw₀ : 0 < w₀) (hw : ∀ c ∈ N, w₀ ≤ wid d T η ϱ σ c)
    (hw' : ∀ c ∈ N, wid d T η ϱ σ c ≤ ω / 2) (hinc : ∀ c ∈ N, ∀ v ∈ boxAt α c, |U (v + lif T η ϱ p c) - U v -
      σ c * (boost (-(p c)) (lif T η ϱ p c)).t| ≤ 2 * τ) (hτ : 2 * τ ≤ w₀) (hτ0 : 0 ≤ τ)
    (hdiv : ∀ v ∈ A, ∫ c in N, (1 - η) * ϱ c / wid d T η ϱ σ c *
      (χ (v - c) - χ (v - lif T η ϱ p c - c)) ≤ -(γ * α ^ (d + 1)))
    (htel : ∫ v in A, ((b.lo (v + time k) : ℝ) / m - b.lo v / m) ≤ k * S) :
    ∃ g : Mink d, ∃ J : Finset (Idx d), (∀ j, j ∈ J ↔ Good b U 𝒯 e ω α (tile α α j + g)) ∧
      ∑ j ∈ J, (1 - η) * ϱ (tile α α j + g) / wid d T η ϱ σ (tile α α j + g) *
        excess b χ (lif T η ϱ p (tile α α j + g)) (wid d T η ϱ σ (tile α α j + g)) (tile α α j + g) ≤
      -(γ * ∫ v, deficit b U 𝒯 e v) +
        2 * ϱ₁ * (volume (band b U A e ω (k + (2 * d + 3) * α))).toReal +
        ϱ₁ / w₀ * (2 * τ * (volume A).toReal + k * S + (volume A).toReal / m) := by
  classical
  have hα := hχ.α_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  have hη := hN.η_le
  have hI := hχ.mass_pos
  have he0' : 0 ≤ e := by linarith
  set u := deficit b U 𝒯 e
  set h := lif T η ϱ p
  set w := wid d T η ϱ σ
  let s : Mink d → ℝ := fun c => (1 - η) * ϱ c / w c
  have hNf : volume N < ∞ := hN.N_bdd.measure_lt_top
  have hAN : A ⊆ N := fun v hv => hN.thick v hv v (by simpa using hR0)
  have hAf : volume A < ∞ := (measure_mono hAN).trans_lt hNf
  have hϱp : ∀ c ∈ N, 0 < (1 - η) * ϱ c := fun c hc =>
    mul_pos (by linarith) (hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc))
  have hϱl : ∀ c ∈ N, (1 - η) * ϱ c ≤ ϱ₁ := fun c hc => by
    have h1 := hN.ϱ_le c hc
    have h2 := hN.ϱ₀_pos.trans_le (hN.ϱ_ge c hc)
    nlinarith [hN.η_nonneg]
  have hwp : ∀ c ∈ N, 0 < w c := fun c hc => hw₀.trans_le (hw c hc)
  have hs0 : ∀ c ∈ N, 0 ≤ s c := fun c hc => (div_pos (hϱp c hc) (hwp c hc)).le
  have hsS : ∀ c ∈ N, s c ≤ ϱ₁ / w₀ := fun c hc =>
    div_le_div₀ ((hϱp c hc).le.trans (hϱl c hc)) (hϱl c hc) hw₀ (hw c hc)
  have hwe : ∀ c, w c = σ c * (boost (-(p c)) (h c)).t := fun c => by
    change _ = σ c * (boost (-(p c)) (lift T ((1 - η) * ϱ c) (p c))).t
    rw [boost_lift]; rfl
  have hum : Measurable u := measurable_deficit b hUm h𝒯m hh
  have hu0 : ∀ v, 0 ≤ u v := deficit_nonneg b
  have hu1 : ∀ v, u v ≤ 1 := deficit_le_one b hU1 he0'
  have huA : ∀ v, u v ≠ 0 → v ∈ A := fun v hv => by
    obtain ⟨h1, -, h2⟩ := deficit_pos b hv
    have : (0 : ℝ) ≤ b.hi v / m := by positivity
    exact hA v h1 (by linarith)
  have hui : Integrable u := by
    refine ((integrable_indicator_iff hAm).2 (integrableOn_const (C := (1 : ℝ)) hAf.ne)).mono'
      hum.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (hu0 v)]
    by_cases hv : u v = 0
    · rw [hv]; exact indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [indicator_of_mem (huA v hv)]; exact hu1 v
  have hσm := hN.σ_meas
  have hϱm := hN.ϱ_meas
  have hwm : Measurable w := hσm.mul (((hϱm.const_mul _).pow_const _).mul_const _)
  have hsm : Measurable s := (hϱm.const_mul _).div hwm
  have hhm : Measurable h := measurable_lif hN.ϱ_meas hN.p_meas
  obtain ⟨x1, x2, x3⟩ := integral_exchange hχ.continuous hχ.nonneg hχ.le_one hχ.integrable hum hu0 hu1
    hui hN.N_meas hNf hsm hs0 hsS hhm
  let Φ : Mink d → ℝ := fun c =>
    N.indicator (fun c => s c * ∫ v, χ (v - c) * (u v - u (v + h c))) c
  have hΦ : ∫ c, Φ c ≤ -(γ * α ^ (d + 1)) * ∫ v, u v := by
    rw [← integral_const_mul]
    refine x3.trans_le (integral_mono x2 (hui.const_mul _) fun v => ?_)
    change u v * _ ≤ -(γ * α ^ (d + 1)) * u v
    by_cases hv : u v = 0
    · rw [hv]; simp
    · have := mul_le_mul_of_nonneg_left (hdiv v (huA v hv)) (hu0 v)
      rw [mul_comm (-(γ * α ^ (d + 1)))]
      exact this
  obtain ⟨K, hK⟩ := exists_finset hα hN.N_bdd
  obtain ⟨g, hg0, hg⟩ := exists_offset hα (Φ := Φ) x1 (N := N)
    (fun c hc => by_contra fun h' => hc (indicator_of_notMem h' _)) hK
  have hp : 0 < α ^ (d + 1) := by positivity
  have hsum : ∑ j ∈ K, Φ (tile α α j + g) ≤ -(γ * ∫ v, u v) := by
    have := hg.trans hΦ
    rw [show -(γ * α ^ (d + 1)) * ∫ v, u v = α ^ (d + 1) * -(γ * ∫ v, u v) by ring] at this
    exact le_of_mul_le_mul_left this hp
  let c : Idx d → Mink d := fun j => tile α α j + g
  have hcenter : ∀ c : Mink d, ∃ y, y ∈ boxAt α c := fun c => ⟨c + time (α / 2), by
    change c + time (α / 2) - c ∈ box α α
    rw [add_sub_cancel_left]
    refine ⟨⟨by change 0 < α / 2; linarith, by change α / 2 < α; linarith⟩, fun i => ⟨?_, ?_⟩⟩
    · change -(α / 2) < (0 : ℝ); linarith
    · change (0 : ℝ) < α / 2; linarith⟩
  have hgoodA : ∀ c, Good b U 𝒯 e ω α c → boxAt α c ⊆ A := fun c hc y hy => by
    obtain ⟨h1, h2⟩ := hc y hy
    have : (0 : ℝ) ≤ b.hi y / m := by positivity
    exact hA y h1 (by linarith)
  have hgoodN : ∀ c, Good b U 𝒯 e ω α c → c ∈ N := fun c hc => by
    obtain ⟨y, hy⟩ := hcenter c
    exact hN.thick y (hgoodA c hc hy) c ((norm_le_of_mem_box hy).trans (by nlinarith))
  have hgoodK : ∀ j, Good b U 𝒯 e ω α (c j) → j ∈ K := fun j hj => hK j g hg0 (hgoodN _ hj)
  let J := K.filter fun j => Good b U 𝒯 e ω α (c j)
  have hJ : ∀ j, j ∈ J ↔ Good b U 𝒯 e ω α (c j) := fun j =>
    ⟨fun hj => (Finset.mem_filter.1 hj).2, fun hj => Finset.mem_filter.2 ⟨hgoodK j hj, hj⟩⟩
  refine ⟨g, J, hJ, ?_⟩
  set a := k + (2 * d + 3) * α
  let f : Mink d → ℝ := fun v => ((b.hi v : ℝ) - b.lo v) / m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast b.m_pos 0
  have hf0 : ∀ v, 0 ≤ f v := fun v => by
    have : (b.lo v : ℝ) + 1 ≤ b.hi v := by exact_mod_cast b.lt v
    exact div_nonneg (by linarith) hm0.le
  have hf1 : ∀ v, f v ≤ 1 := fun v => by
    have : (b.hi v : ℝ) ≤ m := by exact_mod_cast b.le v
    have : (0 : ℝ) ≤ b.lo v := Nat.cast_nonneg _
    exact (div_le_one hm0).2 (by linarith)
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  have hlr := hcast.comp hl
  have hfm : Measurable f := ((hcast.comp hh).sub hlr).div_const _
  have hϱ₁ := hN.ϱ₁_pos
  have hS₀ : 0 ≤ ϱ₁ / w₀ := (div_pos hϱ₁ hw₀).le
  have hgood : ∀ j ∈ J, s (c j) * excess b χ (h (c j)) (w (c j)) (c j) ≤
      Φ (c j) + ϱ₁ / w₀ * (2 * τ * α ^ (d + 1) + ∫ v in boxAt α (c j), f v) := by
    intro j hj
    have hj' := (hJ j).1 hj
    have hc := hgoodN _ hj'
    have h1 := hN.good_le b hχ hUm h𝒯m hl hh hU1 he0' hω.le (hinc _ hc) hc (by nlinarith)
      ((hr _ hc).trans hrδ) ((hr _ hc).trans hrα) hj'
    rw [← hwe] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hs0 _ hc)
    have h3 : Φ (c j) = s (c j) * ∫ v, χ (v - c j) * (u v - u (v + h (c j))) := indicator_of_mem hc _
    have h4 : 0 ≤ ∫ v in boxAt α (c j), f v := integral_nonneg hf0
    have h5 : 2 * τ * (∫ v, χ v) ≤ 2 * τ * α ^ (d + 1) :=
      mul_le_mul_of_nonneg_left hχ.mass_le (by linarith)
    have h6 : 0 ≤ 2 * τ * ∫ v, χ v := by positivity
    have h7 : s (c j) * (2 * τ * (∫ v, χ v) + ∫ v in boxAt α (c j), f v) ≤
        ϱ₁ / w₀ * (2 * τ * α ^ (d + 1) + ∫ v in boxAt α (c j), f v) :=
      mul_le_mul (hsS _ hc) (by linarith) (by linarith) hS₀
    refine h2.trans (le_trans (le_of_eq ?_) (add_le_add h3.ge h7))
    ring
  have hBm := measurableSet_band b hUm hAm hl (e := e) (ω := ω) (a := a)
  have hBf : volume (band b U A e ω a) ≠ ∞ := ne_top_of_le_ne_top hAf.ne (measure_mono fun v hv => hv.1)
  have hbad : ∀ j ∈ K, j ∉ J → -(2 * ϱ₁ * (volume (boxAt α (c j) ∩ band b U A e ω a)).toReal) ≤
      Φ (c j) := by
    intro j _ hj
    by_cases hc : c j ∈ N
    · have h0 := hwp _ hc
      have h8 := hw _ hc
      have h1 := hN.bad_ge b hχ hUm h𝒯m h𝒯 hl hh hU1 hA hAm hk0 hk hk' he0 hω he hm hosc (hinc _ hc) hc hR
        ((hr _ hc).trans hrα) (lift_nonneg hT.le (hϱp _ hc) _)
        (by change σ (c j) * (boost (-(p (c j))) (h (c j))).t + _ ≤ _
            rw [← hwe]; linarith [hw' _ hc])
        (by change 0 ≤ σ (c j) * (boost (-(p (c j))) (h (c j))).t + _
            rw [← hwe]; linarith) (fun hg => hj ((hJ j).2 hg))
      change -((σ (c j) * (boost (-(p (c j))) (h (c j))).t + _) * _) ≤ _ at h1
      rw [← hwe] at h1
      have h3 : Φ (c j) = s (c j) * ∫ v, χ (v - c j) * (u v - u (v + h (c j))) := indicator_of_mem hc _
      rw [h3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (hs0 _ hc))
      set V := (volume (boxAt α (c j) ∩ band b U A e ω a)).toReal
      have hV : 0 ≤ V := ENNReal.toReal_nonneg
      have h4 : s (c j) * (w (c j) + 2 * τ) ≤ 2 * ϱ₁ := by
        calc s (c j) * (w (c j) + 2 * τ) ≤ s (c j) * (2 * w (c j)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hs0 _ hc)
          _ = 2 * ((1 - η) * ϱ (c j)) := by
              change (1 - η) * ϱ (c j) / w (c j) * _ = _
              field_simp
          _ ≤ 2 * ϱ₁ := by linarith [hϱl _ hc]
      have h5 := mul_le_mul_of_nonneg_right h4 hV
      linarith
    · have h3 : Φ (c j) = 0 := indicator_of_notMem hc _
      rw [h3]
      have : 0 ≤ (volume (boxAt α (c j) ∩ band b U A e ω a)).toReal := ENNReal.toReal_nonneg
      have := mul_nonneg hϱ₁.le this
      linarith
  have hsplit : ∑ j ∈ K, Φ (c j) = ∑ j ∈ J, Φ (c j) + ∑ j ∈ K.filter (fun j => ¬ Good b U 𝒯 e ω α (c j)),
      Φ (c j) := (Finset.sum_filter_add_sum_filter_not K _ _).symm
  have y1 := Finset.sum_le_sum hgood
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at y1
  have y2 : -(2 * ϱ₁ * (volume (band b U A e ω a)).toReal) ≤
      ∑ j ∈ K.filter (fun j => ¬ Good b U 𝒯 e ω α (c j)), Φ (c j) := by
    have z1 := Finset.sum_le_sum (s := K.filter (fun j => ¬ Good b U 𝒯 e ω α (c j)))
      fun j hj => hbad j (Finset.mem_filter.1 hj).1 fun h' => (Finset.mem_filter.1 hj).2 ((hJ j).1 h')
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at z1
    refine le_trans (neg_le_neg ?_) z1
    exact mul_le_mul_of_nonneg_left (sum_volume_le hα g _ hBm hBf) (by linarith)
  have hvol : ∀ j, (volume (boxAt α (c j))).toReal = α ^ (d + 1) := fun j => by
    rw [volume_boxAt hα, ENNReal.toReal_ofReal hp.le]
  have hsub : ∀ j ∈ J, boxAt α (c j) ∩ A = boxAt α (c j) := fun j hj =>
    inter_eq_left.2 (hgoodA _ ((hJ j).1 hj))
  have y3 : ∑ j ∈ J, 2 * τ * α ^ (d + 1) ≤ 2 * τ * (volume A).toReal := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (sum_volume_le hα g J hAm hAf.ne)
    change _ = (volume (boxAt α (c j) ∩ A)).toReal
    rw [hsub j hj]; exact (hvol j).symm
  have ilo : ∀ s : ℝ, IntegrableOn (fun v => (b.lo (v + time s) : ℝ) / m) A := fun s => by
    refine Measure.integrableOn_of_bounded (M := 1) hAf.ne
      ((hlr.comp (measurable_add_const _)).div_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_le_one hm0]
    exact_mod_cast (by have := b.lt (v + time s); have := b.le (v + time s); omega)
  have ifA : IntegrableOn f A := Measure.integrableOn_of_bounded (M := 1) hAf.ne
    hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hf0 v)]; exact hf1 v)
  have ilo0 : IntegrableOn (fun v => (b.lo v : ℝ) / m) A := by
    refine (ilo 0).congr (Filter.Eventually.of_forall fun v => ?_)
    change (b.lo (v + 0) : ℝ) / m = _; rw [add_zero]
  have y4 : ∑ j ∈ J, ∫ v in boxAt α (c j), f v ≤ k * S + (volume A).toReal / m := by
    rw [← integral_biUnion_finset J (fun j _ => measurableSet_boxAt α _)
      (fun j _ k _ hjk => boxAt_disjoint hα g hjk)
      (fun j hj => ifA.mono_set (hgoodA _ ((hJ j).1 hj)))]
    have z1 : ∫ v in ⋃ j ∈ J, boxAt α (c j), f v ≤ ∫ v in A, f v :=
      setIntegral_mono_set ifA (Filter.Eventually.of_forall hf0)
        (Filter.Eventually.of_forall (iUnion₂_subset fun j hj => hgoodA _ ((hJ j).1 hj)))
    have z2 : ∫ v in A, f v ≤ ∫ v in A, (((b.lo (v + time k) : ℝ) / m - b.lo v / m) + 1 / m) := by
      refine setIntegral_mono_on ifA (((ilo k).sub ilo0).add (integrableOn_const hAf.ne)) hAm
        fun v hv => ?_
      have h6 : (b.hi v : ℝ) ≤ b.lo (v + time k) + 1 := by exact_mod_cast hk v (hAN hv)
      change ((b.hi v : ℝ) - b.lo v) / m ≤ _
      rw [← sub_div, ← add_div]; gcongr; linarith
    have z3 : ∫ v in A, (((b.lo (v + time k) : ℝ) / m - b.lo v / m) + 1 / m) =
        (∫ v in A, ((b.lo (v + time k) : ℝ) / m - b.lo v / m)) + (volume A).toReal / m := by
      have i6 : IntegrableOn (fun v => (b.lo (v + time k) : ℝ) / m - b.lo v / m) A := (ilo k).sub ilo0
      rw [integral_add i6 (integrableOn_const hAf.ne), setIntegral_const,
        smul_eq_mul, Measure.real]
      ring
    linarith
  have y5 := mul_le_mul_of_nonneg_left (add_le_add y3 y4) hS₀
  have y6 : ∑ j ∈ J, Φ (c j) ≤ -(γ * ∫ v, u v) + 2 * ϱ₁ * (volume (band b U A e ω a)).toReal := by
    have : ∑ j ∈ K, Φ (c j) ≤ -(γ * ∫ v, u v) := hsum
    linarith
  refine y1.trans ((add_le_add y6 y5).trans (le_of_eq ?_))
  ring

end UniverseBirth
