/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.NoFirstEvent.SlowGrowth
public import UniverseBirth.Threshold.BirthBlur

/-!
# No birth if `ℓ` is unbounded (Theorem B (1))

One scale is enough. Let `ℓ = L` be large at an instant `s`. By regularity `ℓ ≥ L (j + 2)^{-C}` while the
level is at most `log V(s) + j + 1`. So the past of an event at a level at least `log V(s) + j + 1`
contains a column of volume at least `c V(s) L^d e^{j/2}`. Hence the events with at most
`c V(s) L^d / 2` predecessors have a mean number at most `C' V(s)` per unit of space, and
`escapes_of_sparse` applies, since `L^{-d}` tends to zero along a sequence of instants.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

namespace Hyp

open Expansion

variable {E : Expansion} {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω}
  [IsProbabilityMeasure Pr] {X : Ω → Set (E.Spacetime d)}

/-- Late events with few predecessors: space is cut into cells of radius `h`. This is
`lintegral_slab_few`, where `h = 1/2`. -/
lemma slab_few {h : ℝ} (hh : 0 < h) (hX : IsPoissonProcess (E.vol d) Pr X) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : slab E d J < ∞) {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q)
    (hQf : volume Q < ∞) {K : ℕ} {e : ℝ}
    (P : EuclideanSpace ℝ (Fin d) → Set (E.Spacetime d))
    (hP : ∀ c, MeasurableSet (P c)) (hPf : ∀ c, E.vol d (P c) < ∞)
    (hPJ : ∀ c, ∀ p ∈ P c, p.time ∉ J)
    (hPpast : ∀ c, ∀ x : E.Spacetime d, x.time ∈ J → ‖x.position - c‖ ≤ h → P c ⊆ Iic x)
    (hK : ∀ c, 2 * (K : ℝ) ≤ (E.vol d (P c)).toReal) (he : ∀ c, e ≤ (E.vol d (P c)).toReal) :
    ∃ g : Ω → ℝ≥0∞, Measurable g ∧
      (∀ ω, (({x ∈ X ω | x.time ∈ J ∧ x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K}).encard : ℝ≥0∞)
        ≤ g ω) ∧
      ∫⁻ ω, g ω ∂Pr ≤ slab E d J * volume Q * ENNReal.ofReal (Real.exp (-(e / 8))) := by
  obtain ⟨c, hc⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  let b : ℕ → Set (EuclideanSpace ℝ (Fin d)) := disjointed fun i => Metric.ball (c i) h
  have hb : ∀ i, MeasurableSet (b i) := MeasurableSet.disjointed fun i => measurableSet_ball
  have hbd : Pairwise (Function.onFun Disjoint b) := disjoint_disjointed _
  have hbU : ⋃ i, b i = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := hc.exists_dist_lt x hh
    exact mem_iUnion.2 ⟨i, hi⟩
  let A : ℕ → Set (E.Spacetime d) := fun i => {p | p.time ∈ J ∧ p.position ∈ Q ∩ b i}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (measurable_time hJ).inter (measurable_position (hQ.inter (hb i)))
  have hAv : ∀ i, E.vol d (A i) = slab E d J * volume (Q ∩ b i) := fun i =>
    vol_prod hJ (hQ.inter (hb i))
  have hAf : ∀ i, E.vol d (A i) < ∞ := fun i => by
    rw [hAv]; exact ENNReal.mul_lt_top hJf ((measure_mono inter_subset_left).trans_lt hQf)
  let g : ℕ → Ω → ℝ≥0∞ := fun i ω => ((X ω ∩ A i).encard : ℝ≥0∞) *
    {ω | (X ω ∩ P (c i)).encard ≤ K}.indicator 1 ω
  have hg : ∀ i, Measurable (g i) := fun i => (measurable_encard hX (hA i)).mul
    (measurable_one.indicator (hX.measurable_count _ (hP _)
      (MeasurableSet.of_discrete (s := Iic (K : ℕ∞)))))
  refine ⟨fun ω => ∑' i, g i ω, by
      simp only [tsum_eq_iSup_sum]
      exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun i _ => hg i, fun ω => ?_, ?_⟩
  · let S : ℕ → Set (E.Spacetime d) := fun i => {x ∈ X ω ∩ A i | (X ω ∩ Iic x).encard ≤ K}
    have h1 : {x ∈ X ω | x.time ∈ J ∧ x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K} ⊆ ⋃ i, S i := by
      rintro x ⟨h1, h2, h3, h4⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hbU ▸ mem_univ x.position)
      exact mem_iUnion.2 ⟨i, ⟨h1, h2, h3, hi⟩, h4⟩
    refine le_trans (by exact_mod_cast encard_le_encard h1) ((encard_iUnion_le_tsum S).trans ?_)
    refine tsum_le_tsum fun i => ?_
    rcases (S i).eq_empty_or_nonempty with h0 | ⟨x, hx, hxK⟩
    · rw [h0]; simp
    · have h2 : ω ∈ {ω | (X ω ∩ P (c i)).encard ≤ K} := by
        refine (encard_le_encard (inter_subset_inter_right _ (hPpast (c i) x hx.2.1 ?_))).trans hxK
        have := disjointed_subset _ _ hx.2.2.2
        rw [Metric.mem_ball, dist_eq_norm] at this
        exact this.le
      simp only [g, indicator_of_mem h2, Pi.one_apply, mul_one]
      exact_mod_cast encard_le_encard (sep_subset _ _)
  · rw [lintegral_tsum fun i => (hg i).aemeasurable]
    have h2 : ∀ i, ∫⁻ ω, g i ω ∂Pr ≤
        slab E d J * volume (Q ∩ b i) * ENNReal.ofReal (Real.exp (-(e / 8))) := by
      intro i
      refine (lintegral_few hX (hA i) (hAf i) (hP _) (hPf _) ?_ (hK _)).trans ?_
      · exact Set.disjoint_left.2 fun p hp hp' => hPJ _ p hp' hp.1
      · rw [hAv]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        have := he (c i)
        linarith
    refine (tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    refine mul_le_mul_left (mul_le_mul_right ?_ _) _
    rw [← measure_iUnion (fun i j hij => (hbd hij).mono inter_subset_right inter_subset_right)
      fun i => hQ.inter (hb i)]
    exact measure_mono (iUnion_subset fun i => inter_subset_left)

/-- The past of an event contains a column. -/
lemma column_subset {s r h : ℝ} (hs : s ∈ E.I) {c : EuclideanSpace ℝ (Fin d)} {x : E.Spacetime d}
    (hsx : s ≤ x.time) (hx : ‖x.position - c‖ ≤ h) (hr : r + h ≤ E.eta s x.time) :
    column E d s r c ⊆ Iic x := by
  intro p hp
  have h1 : p.time ≤ s := hp.1
  have h2 : ‖p.position - c‖ ≤ r := by rw [← dist_eq_norm]; exact hp.2
  refine le_def.2 ⟨h1.trans hsx, ?_⟩
  have h3 := eta_mono p.time_mem hs x.time_mem x.time_mem h1 le_rfl
  have h4 : ‖x.position - p.position‖ ≤ ‖x.position - c‖ + ‖p.position - c‖ := by
    rw [← sub_sub_sub_cancel_right _ _ c]; exact norm_sub_le _ _
  linarith

/-- A power of `j + 2` is at most a constant times `e^{j/2}`. -/
lemma exists_log_le (A : ℝ) (hA : 0 ≤ A) : ∃ B : ℝ, ∀ j : ℕ, A * Real.log (j + 2) ≤ j / 2 + B := by
  refine ⟨1 + A * Real.log (2 * (A + 1)), fun j => ?_⟩
  have h0 : (0 : ℝ) < j + 2 := by positivity
  have h1 : (0 : ℝ) < 2 * (A + 1) := by positivity
  have h2 := Real.log_le_self (x := ((j : ℝ) + 2) / (2 * (A + 1))) (by positivity)
  rw [Real.log_div h0.ne' h1.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hA
  have h4 : A * (((j : ℝ) + 2) / (2 * (A + 1))) ≤ (j + 2) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h1 two_pos]
    nlinarith
  linarith

/-- The constant in the bound on the mean number of events with few predecessors. -/
noncomputable def total : ℝ := Real.exp 1 + ∑' j : ℕ, 24 * Real.exp 2 * Real.exp (-(j : ℝ))

lemma summable_total : Summable fun j : ℕ => 24 * Real.exp 2 * Real.exp (-(j : ℝ)) :=
  Real.summable_exp_neg_nat.mul_left _

lemma total_pos : 0 < total :=
  add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg fun _ => by positivity)

lemma exp_step (j : ℕ) {M : ℝ} (hM : 8 ≤ M) :
    Real.exp (j + 2) * Real.exp (-(M * Real.exp (j / 2) / 8))
      ≤ 24 * Real.exp 2 * Real.exp (-(j : ℝ)) := by
  set y := Real.exp ((j : ℝ) / 2)
  have hy : 0 < y := Real.exp_pos _
  have h1 : y ^ 4 / 24 ≤ Real.exp y := by
    have := Real.pow_div_factorial_le_exp y hy.le 4
    norm_num [Nat.factorial] at this
    exact this
  have h2 : y ^ 4 = Real.exp (2 * j) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp (-(M * y / 8)) ≤ 24 * Real.exp (-(2 * j)) := by
    refine (Real.exp_le_exp.2 (by nlinarith : -(M * y / 8) ≤ -y)).trans ?_
    rw [Real.exp_neg, Real.exp_neg, ← h2, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans_eq ?_
  have h4 : Real.exp ((j : ℝ) + 2) * Real.exp (-(2 * j)) = Real.exp 2 * Real.exp (-(j : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination 24 * h4

/-- **Few events have few predecessors**, with one scale `s`. -/
lemma sparse_bound (hE : E.FinitePasts d) (hV : E.InfiniteVolume d)
    (hX : IsPoissonProcess (E.vol d) Pr X) {t₀ C B : ℝ} (h : Regular E d t₀ C)
    (hB : ∀ j : ℕ, d * C * Real.log (j + 2) ≤ j / 2 + B) {s : ℝ} (hs : s ∈ E.I) (h0 : t₀ ≤ s) {M : ℝ}
    (hM : M = unitVol d * (1 / 2) ^ d * Real.exp (-B) * (E.v d s * E.ell d s ^ d)) (hM8 : 8 ≤ M)
    {K : ℕ} (hK : 2 * (K : ℝ) ≤ M) (T : ℝ)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : MeasurableSet Q) :
    ∫⁻ ω, ((sparse (X ω) T Q K).encard : ℝ≥0∞) ∂Pr ≤ ENNReal.ofReal (E.v d s * total) * volume Q := by
  have hvs := v_pos hE hs
  have hls := ell_pos hE hs
  have hl1 := h.level_ge hE hs h0
  have hω := unitVol_pos d
  rcases eq_or_ne (volume Q) ∞ with hQf | hQf
  · rw [hQf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hvs total_pos)).ne']
    exact le_top
  have hQf : volume Q < ∞ := lt_top_iff_ne_top.2 hQf
  -- the instants
  choose u huI hsu hul using fun j : ℕ => exists_level hE hV hs
    (u := Real.log (E.v d s) + j) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hvu : ∀ j, E.v d (u j) = E.v d s * Real.exp j := fun j => by
    rw [← Real.exp_log (v_pos hE (huI j)), hul, Real.exp_add, Real.exp_log hvs]
  have hule : ∀ j, u j ≤ u (j + 1) := fun j => by
    by_contra hc
    have := level_mono hE (huI (j + 1)) (huI j) (not_le.1 hc).le
    rw [hul, hul] at this; push_cast at this; linarith
  let ρ : ℕ → ℝ := fun j => E.ell d s * Real.exp (-(C * Real.log (j + 2)))
  have hρ : ∀ j, 0 < ρ j := fun j => mul_pos hls (Real.exp_pos _)
  have hlight : ∀ j, ρ j ≤ E.eta (u j) (u (j + 1)) := fun j => by
    have h1 := eta_ge hE (huI j) (huI (j + 1)) (hule j) (m := ρ j) fun w hw => by
      have hwI := I_ordConnected.out (huI j) (huI (j + 1)) hw
      refine h.ell_ge hE hs hwI h0 ((hsu j).trans hw.1) ?_
      have h2 := level_mono hE hwI (huI (j + 1)) hw.2
      rw [hul] at h2; push_cast at h2
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    rw [hul, hul] at h1; push_cast at h1
    linarith
  -- the columns
  have hcol : ∀ (j : ℕ) c, M * Real.exp ((j : ℝ) / 2) ≤ (E.vol d (column E d (u j) (ρ j / 2) c)).toReal := by
    intro j c
    have hρj := hρ j
    rw [vol_column hE (huI j) (by positivity) c, ENNReal.toReal_ofReal (by
      have := v_pos hE (huI j); positivity), hvu, hM]
    have h1 : ρ j ^ d = E.ell d s ^ d * Real.exp (-(d * C * Real.log (j + 2))) := by
      simp only [ρ]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have h2 : Real.exp (-B) * Real.exp ((j : ℝ) / 2)
        ≤ Real.exp j * Real.exp (-(d * C * Real.log (j + 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hB j])
    have h3 : 0 ≤ unitVol d * (1 / 2) ^ d * (E.v d s * E.ell d s ^ d) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    rw [div_eq_mul_one_div (ρ j), mul_pow (ρ j), h1]
    linarith
  have hcolf : ∀ j c, E.vol d (column E d (u j) (ρ j / 2) c) < ∞ := fun j c => by
    rw [vol_column hE (huI j) (by have := hρ j; positivity) c]; exact ENNReal.ofReal_lt_top
  -- the slabs
  have hslab : ∀ j, slab E d (Ioc (u (j + 1)) (u (j + 2)))
      ≤ ENNReal.ofReal (E.v d s * Real.exp (j + 2)) := fun j => by
    refine (slab_Ioc hE (huI (j + 1)) (huI (j + 2)) (hule (j + 1))).trans_le
      (ENNReal.ofReal_le_ofReal ?_)
    have h1 := v_pos hE (huI (j + 1))
    have h2 := hvu (j + 2)
    push_cast at h2
    linarith
  have hg : ∀ j, ∃ g : Ω → ℝ≥0∞, Measurable g ∧
      (∀ ω, (({x ∈ X ω | x.time ∈ Ioc (u (j + 1)) (u (j + 2)) ∧ x.position ∈ Q ∧
        (X ω ∩ Iic x).encard ≤ K}).encard : ℝ≥0∞) ≤ g ω) ∧
      ∫⁻ ω, g ω ∂Pr ≤ ENNReal.ofReal (E.v d s * (24 * Real.exp 2 * Real.exp (-(j : ℝ))))
        * volume Q := by
    intro j
    obtain ⟨g, h1, h2, h3⟩ := slab_few (h := ρ j / 2) (half_pos (hρ j)) hX
      (J := Ioc (u (j + 1)) (u (j + 2))) measurableSet_Ioc
      ((hslab j).trans_lt ENNReal.ofReal_lt_top) hQ hQf (K := K) (e := M * Real.exp (j / 2))
      (fun c => column E d (u j) (ρ j / 2) c) (fun c => measurableSet_column _ _ _) (hcolf j)
      (fun c p hp hpJ => absurd hpJ.1 (not_lt.2 (le_trans hp.1 (hule j))))
      (fun c x hxJ hxc => column_subset (huI j) ((hule j).trans hxJ.1.le) hxc (by
        have := eta_mono (huI j) (huI j) (huI (j + 1)) x.time_mem le_rfl hxJ.1.le
        linarith [hlight j]))
      (fun c => hK.trans (le_trans (b := M * Real.exp ((j : ℝ) / 2)) (by
        have : 1 ≤ Real.exp ((j : ℝ) / 2) := Real.one_le_exp (by positivity)
        nlinarith) (hcol j c))) (hcol j)
    refine ⟨g, h1, h2, h3.trans ?_⟩
    rw [mul_right_comm]
    refine mul_le_mul_left ?_ _
    refine (mul_le_mul_left (hslab j) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_step j hM8) hvs.le)
  choose g hg1 hg2 hg3 using hg
  let A : Set (E.Spacetime d) := {p | p.time ∈ Iic (u 1) ∧ p.position ∈ Q}
  have hA : MeasurableSet A := (measurable_time measurableSet_Iic).inter (measurable_position hQ)
  have hAv : E.vol d A = ENNReal.ofReal (E.v d s * Real.exp 1) * volume Q := by
    have h1 := hvu 1
    rw [Nat.cast_one] at h1
    rw [← h1, v, ENNReal.ofReal_toReal (V_lt_top hE (huI 1)).ne]
    exact vol_prod measurableSet_Iic hQ
  have hAf : E.vol d A < ∞ := by rw [hAv]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hQf
  have hpt : ∀ ω, ((sparse (X ω) T Q K).encard : ℝ≥0∞)
      ≤ ((X ω ∩ A).encard : ℝ≥0∞) + ∑' j, g j ω := by
    intro ω
    let S : ℕ → Set (E.Spacetime d) := fun j => {x ∈ X ω | x.time ∈ Ioc (u (j + 1)) (u (j + 2)) ∧
      x.position ∈ Q ∧ (X ω ∩ Iic x).encard ≤ K}
    have h1 : sparse (X ω) T Q K ⊆ (X ω ∩ A) ∪ ⋃ j, S j := by
      rintro x ⟨hx1, -, hx3, hx4⟩
      by_cases hx : x.time ≤ u 1
      · exact Or.inl ⟨hx1, hx, hx3⟩
      have hex : ∃ n : ℕ, x.time ≤ u (n + 1) := by
        obtain ⟨n, hn⟩ := exists_nat_ge (Real.log (E.v d x.time) - Real.log (E.v d s))
        refine ⟨n, ?_⟩
        by_contra hc
        have := level_mono hE (huI (n + 1)) x.time_mem (not_le.1 hc).le
        rw [hul] at this; push_cast at this; linarith
      classical
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h2 => by
        have := Nat.find_spec hex
        rw [h2] at this; exact hx this
      have h2 := Nat.find_spec hex
      have h3 := Nat.find_min hex (m := k) (by omega)
      rw [hk] at h2
      exact Or.inr (mem_iUnion.2 ⟨k, hx1, ⟨not_le.1 h3, h2⟩, hx3, hx4⟩)
    calc ((sparse (X ω) T Q K).encard : ℝ≥0∞)
        ≤ ((X ω ∩ A).encard : ℝ≥0∞) + ((⋃ j, S j).encard : ℝ≥0∞) := by
          exact_mod_cast (encard_le_encard h1).trans (encard_union_le _ _)
      _ ≤ _ := by
          gcongr
          exact (encard_iUnion_le_tsum S).trans (tsum_le_tsum fun j => hg2 j ω)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_encard hX hA), lintegral_encard hX hA hAf, hAv,
    lintegral_tsum fun j => (hg1 j).aemeasurable]
  refine (add_le_add le_rfl (tsum_le_tsum hg3)).trans ?_
  rw [ENNReal.tsum_mul_right, ← add_mul, ← ENNReal.ofReal_tsum_of_nonneg
    (fun j => by positivity) (summable_total.mul_left _), tsum_mul_left,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hvs.le (tsum_nonneg fun _ => by positivity)),
    ← mul_add]
  rfl

/-- If `ℓ` is unbounded at late times, there is almost surely no order-invariant measure. -/
theorem unboundedNoBirth : UnboundedNoBirth.{u} := by
  intro d hd E hE hR hL Ω _ Pr _ X hX
  obtain ⟨t₀, C, h⟩ := exists_regular hd hE hR
  obtain ⟨B, hB⟩ := exists_log_le (d * C) (mul_nonneg (Nat.cast_nonneg d) h.nonneg)
  unfold EllBounded at hL
  push Not at hL
  set c := unitVol d * (1 / 2) ^ d * Real.exp (-B)
  have hc : 0 < c := by have := unitVol_pos d; positivity
  choose s hs h0 hℓ using fun m : ℕ => hL t₀ h.mem (m + 1 + 8 / c)
  have hc8 : 0 < 8 / c := by positivity
  let M : ℕ → ℝ := fun m => c * (E.v d (s m) * E.ell d (s m) ^ d)
  have hv : ∀ m, 1 ≤ E.v d (s m) := fun m => by
    by_contra hc
    linarith [Real.log_nonpos (v_pos hE (hs m)).le (not_le.1 hc).le, h.level_ge hE (hs m) (h0 m)]
  -- `M` is at least a multiple of the volume
  have hMv : ∀ m : ℕ, c * E.v d (s m) * (m + 1 + 8 / c) ≤ M m := fun m => by
    have h1 : 1 ≤ E.ell d (s m) := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [hℓ m]
    have h2 : E.ell d (s m) ≤ E.ell d (s m) ^ d := le_self_pow₀ h1 (by omega)
    have h3 : 0 ≤ c * E.v d (s m) := mul_nonneg hc.le (zero_le_one.trans (hv m))
    refine (mul_le_mul_of_nonneg_left ((hℓ m).le.trans h2) h3).trans_eq ?_
    simp only [M]; ring
  have hM8 : ∀ m, 8 ≤ M m := fun m => by
    refine le_trans ?_ (hMv m)
    have h1 : c * (8 / c) = 8 := by field_simp
    have h2 : c ≤ c * E.v d (s m) := le_mul_of_one_le_right hc.le (hv m)
    have h3 := mul_le_mul_of_nonneg_right h2 hc8.le
    have h4 : 0 ≤ c * E.v d (s m) * ((m : ℝ) + 1) :=
      mul_nonneg (mul_nonneg hc.le (zero_le_one.trans (hv m))) (by positivity)
    linarith
  let K : ℕ → ℕ := fun m => ⌊M m / 2⌋₊
  have hK1 : ∀ m, 2 * (K m : ℝ) ≤ M m := fun m => by
    have := Nat.floor_le (by linarith [hM8 m] : 0 ≤ M m / 2)
    change (K m : ℝ) ≤ _ at this
    linarith
  have hK2 : ∀ m, M m / 4 ≤ K m := fun m => by
    have := Nat.lt_floor_add_one (M m / 2)
    change _ < (K m : ℝ) + 1 at this
    linarith [hM8 m]
  have hK0 : ∀ m, 0 < K m := fun m => by
    have : (0 : ℝ) < K m := by linarith [hM8 m, hK2 m]
    exact_mod_cast this
  have key := escapes_of_sparse hE hX (K := K) (μ := fun m => E.v d (s m) * total) hK0
    (fun m => mul_nonneg (zero_le_one.trans (hv m)) total_pos.le) ?_ fun m T _ Q hQ =>
      sparse_bound hE hR.1 hX h hB (hs m) (h0 m) (M := M m) rfl (hM8 m) (hK1 m) T hQ
  · filter_upwards [key] with ω hω using hω.1
  have h1 : Tendsto (fun m : ℕ => 4 * total / c * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 * total / c)
  refine squeeze_zero (fun m => div_nonneg (mul_nonneg (zero_le_one.trans (hv m)) total_pos.le)
    (Nat.cast_nonneg _)) (fun m => ?_) h1
  have hv0 := zero_lt_one.trans_le (hv m)
  have h2 : c * E.v d (s m) * ((m : ℝ) + 1) / 4 ≤ K m := by
    have h3 := mul_pos (mul_pos hc hv0) hc8
    linarith [hK2 m, hMv m]
  refine (div_le_div_of_nonneg_left (mul_nonneg hv0.le total_pos.le) (by positivity) h2).trans_eq ?_
  field_simp

end Hyp

end UniverseBirth
