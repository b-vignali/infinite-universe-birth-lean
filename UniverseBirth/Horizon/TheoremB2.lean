/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Basic.Poisson
public import UniverseBirth.Horizon.Assembly

/-!
# Theorem B (2): with a horizon and `V → ∞`, a faithful order-invariant measure

In a set of events with finite pasts and infinitely many points in every cylinder
up to the end of time, every event belongs to a down-set in which each element is incomparable to
finitely many others. As in the article, the chain is chosen with strictly timelike steps.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

universe u

namespace UniverseBirth

open Classical

namespace Expansion

variable {E : Expansion} {d : ℕ}

lemma le_def {p q : E.Spacetime d} :
    p ≤ q ↔ p.time ≤ q.time ∧ ‖q.position - p.position‖ ≤ E.eta p.time q.time := Iff.rfl

lemma Spacetime.time_mem (p : E.Spacetime d) : p.time ∈ E.I := p.2

lemma measurable_time : Measurable (Spacetime.time : E.Spacetime d → ℝ) :=
  measurable_fst.comp measurable_subtype_coe

lemma measurable_position : Measurable (Spacetime.position : E.Spacetime d → _) :=
  measurable_snd.comp measurable_subtype_coe

lemma inv_nonneg {t : ℝ} (ht : t ∈ E.I) : 0 < (E.a t)⁻¹ := inv_pos.2 (E.pos t ht.1 ht.2)

lemma eta_pos {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (h : s < t) : 0 < E.eta s t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_inv hs ht)
    (fun u hu => inv_nonneg (I_ordConnected.out hs ht (Ioo_subset_Icc_self hu))) h

lemma eta_nonneg {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (h : s ≤ t) : 0 ≤ E.eta s t := by
  rcases h.eq_or_lt with rfl | h
  · simp [eta]
  · exact (eta_pos hs ht h).le

/-- After every time there is a later one. -/
lemma exists_later {t : ℝ} (ht : t ∈ E.I) : ∃ q : ℚ, (q : ℝ) ∈ E.I ∧ t < q := by
  obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt ht.2
  exact ⟨q, ⟨ht.1.trans h1, h2⟩, by exact_mod_cast h1⟩

variable (E) in
/-- An increasing sequence of times tending to the end. -/
lemma exists_times : ∃ T : ℕ → ℝ, Monotone T ∧ (∀ n, T n ∈ E.I) ∧ ∀ t ∈ E.I, ∃ n, t < T n := by
  obtain ⟨t₀, ht₀⟩ := E.nonempty
  have ht₀ : t₀ ∈ E.I := ht₀
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  let g : ℕ → ℝ := fun n => if ((f n : ℚ) : ℝ) ∈ E.I then (f n : ℝ) else t₀
  have hg : ∀ n, g n ∈ E.I := fun n => by
    simp only [g]; split_ifs with h
    · exact h
    · exact ht₀
  refine ⟨partialSups g, (partialSups g).monotone, fun n => ?_, fun t ht => ?_⟩
  · induction n with
    | zero => simpa using hg 0
    | succ n ih =>
      rw [partialSups_add_one]
      rcases max_choice (partialSups g n) (g (n + 1)) with h | h
      · rw [h]; exact ih
      · rw [h]; exact hg _
  · obtain ⟨q, h1, h2⟩ := exists_later ht
    obtain ⟨n, rfl⟩ := hf q
    refine ⟨n, h2.trans_le ?_⟩
    have := le_partialSups g n
    simpa only [g, ite_eq_left h1] using this

/-! ### The conformal time that remains -/

/-- `η₊ - η(t)`. -/
noncomputable def rem (E : Expansion) (t : ℝ) : ℝ := ∫ u in E.I ∩ Ioi t, (E.a u)⁻¹

lemma measurableSet_I : MeasurableSet E.I := I_ordConnected.measurableSet

lemma integrable_rem (h : E.Horizon) {t : ℝ} (ht : t ∈ E.I) :
    IntegrableOn (fun u => (E.a u)⁻¹) (E.I ∩ Ioi t) := by
  obtain ⟨t₀, h0, h1⟩ := h
  have h2 : IntegrableOn (fun u => (E.a u)⁻¹) (uIcc t t₀) :=
    (continuousOn_inv.mono (I_ordConnected.uIcc_subset ht h0)).integrableOn_compact isCompact_uIcc
  refine (h2.union h1).mono_set fun u ⟨hu1, hu2⟩ => ?_
  rcases le_total u t₀ with h | h
  · exact Or.inl (Icc_subset_uIcc ⟨(mem_Ioi.1 hu2).le, h⟩)
  · exact Or.inr ⟨hu1, h⟩

lemma eta_eq_rem (h : E.Horizon) {s t : ℝ} (hs : s ∈ E.I) (ht : t ∈ E.I) (hst : s ≤ t) :
    E.eta s t = E.rem s - E.rem t := by
  have h1 : E.I ∩ Ioi s = Ioc s t ∪ (E.I ∩ Ioi t) := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_union, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt u t with h | h
      · exact Or.inl ⟨h2, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨I_ordConnected.out hs ht ⟨h1.le, h2⟩, h1⟩
      · exact ⟨h1, hst.trans_lt h2⟩
  rw [rem, h1, setIntegral_union, eta, intervalIntegral.integral_of_le hst, rem]
  · ring
  · rw [Set.disjoint_left]
    exact fun u hu hu' => absurd hu.2 (not_le.2 hu'.2)
  · exact measurableSet_I.inter measurableSet_Ioi
  · exact (integrable_rem h hs).mono_set (h1 ▸ subset_union_left)
  · exact integrable_rem h ht

lemma rem_nonneg {t : ℝ} : 0 ≤ E.rem t :=
  setIntegral_nonneg (measurableSet_I.inter measurableSet_Ioi) fun _ hu => (inv_nonneg hu.1).le

lemma rem_small (h : E.Horizon) {ε : ℝ} (hε : 0 < ε) : ∃ t ∈ E.I, E.rem t < ε := by
  obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
  have h1 := tendsto_setIntegral_of_antitone (μ := volume) (f := fun u => (E.a u)⁻¹)
    (s := fun n => E.I ∩ Ioi (T n)) (fun n => measurableSet_I.inter measurableSet_Ioi)
    (fun m n hmn => inter_subset_inter_right _ (Ioi_subset_Ioi (hT1 hmn)))
    ⟨0, integrable_rem h (hT2 0)⟩
  have h2 : ⋂ n, E.I ∩ Ioi (T n) = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨n, hn⟩ := hT3 u (mem_iInter.1 hu 0).1
    exact absurd (mem_iInter.1 hu n).2 (not_lt.2 hn.le)
  rw [h2, setIntegral_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  exact ⟨T n, hT2 n, hn⟩

/-- A causal relation bounds the distance by the difference of the remaining conformal times. -/
lemma norm_le_of_le (h : E.Horizon) {p q : E.Spacetime d} (hpq : p ≤ q) :
    ‖q.position - p.position‖ ≤ E.rem p.time - E.rem q.time :=
  hpq.2.trans_eq (eta_eq_rem h p.time_mem q.time_mem hpq.1)

/-! ### Chains -/

/-- The cylinder of the events after `τ` with position in the ball of centre `q` and radius `r`. -/
def cylinder (E : Expansion) (d : ℕ) (τ : ℝ) (q : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Set (E.Spacetime d) := {p | τ < p.time ∧ p.position ∈ Metric.ball q r}

variable {S : Set (E.Spacetime d)}

/-- Every event is the bottom of a chain with strictly timelike steps that goes to the end of
time. -/
lemma exists_chain (hinf : ∀ τ ∈ E.I, ∀ q, ∀ r > 0, (S ∩ E.cylinder d τ q r).Nonempty)
    {x : E.Spacetime d} (hx : x ∈ S) : ∃ c : ℕ → E.Spacetime d, c 0 = x ∧ (∀ n, c n ∈ S) ∧
      (∀ n, (c n).time < (c (n + 1)).time ∧
        ‖(c (n + 1)).position - (c n).position‖ < E.eta (c n).time (c (n + 1)).time) ∧
      ∀ t ∈ E.I, ∃ n, t < (c n).time := by
  obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
  have hnext : ∀ n : ℕ, ∀ c : S, ∃ c' : S, T n < (c' : E.Spacetime d).time ∧
      (c : E.Spacetime d).time < (c' : E.Spacetime d).time ∧
      ‖(c' : E.Spacetime d).position - (c : E.Spacetime d).position‖
        < E.eta (c : E.Spacetime d).time (c' : E.Spacetime d).time := by
    rintro n ⟨c, hc⟩
    obtain ⟨t, h1, h2⟩ := exists_later c.2
    have hm : max (t : ℝ) (T n) ∈ E.I := by
      rcases max_choice (t : ℝ) (T n) with h | h
      · rw [h]; exact h1
      · rw [h]; exact hT2 n
    have hlt : c.time < max (t : ℝ) (T n) := lt_max_of_lt_left h2
    obtain ⟨c', hc', h3, h4⟩ := hinf _ hm c.position _ (eta_pos c.time_mem hm hlt)
    refine ⟨⟨c', hc'⟩, (le_max_right _ _).trans_lt h3, hlt.trans h3, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at h4
    refine h4.trans_le ?_
    have : E.eta c.time (max (t : ℝ) (T n)) + E.eta (max (t : ℝ) (T n)) c'.time
        = E.eta c.time c'.time := eta_add c.time_mem hm c'.2
    have := eta_nonneg hm c'.time_mem h3.le
    change _ ≤ E.eta c.time c'.time
    linarith
  choose nx h1 h2 h3 using hnext
  obtain ⟨c, hc0, hcs⟩ : ∃ c : ℕ → S, c 0 = ⟨x, hx⟩ ∧ ∀ n, c (n + 1) = nx n (c n) :=
    ⟨fun n => Nat.rec ⟨x, hx⟩ (fun n c => nx n c) n, rfl, fun _ => rfl⟩
  refine ⟨fun n => c n, by simp only [hc0], fun n => (c n).2, fun n => ?_, fun t ht => ?_⟩
  · simp only [hcs]
    exact ⟨h2 n (c n), h3 n (c n)⟩
  · obtain ⟨n, hn⟩ := hT3 t ht
    refine ⟨n + 1, ?_⟩
    simp only [hcs]
    exact hn.trans (h1 n (c n))

/-- The events of `S` below a chain. -/
def below (S : Set (E.Spacetime d)) (c : ℕ → E.Spacetime d) : Set (E.Spacetime d) :=
  {z ∈ S | ∃ n, z ≤ c n}

/-- With a horizon, each element of the set below such a chain is incomparable to finitely many
others. -/
lemma finite_incomparable (h : E.Horizon) (hfin : ∀ q : E.Spacetime d, (S ∩ Iic q).Finite)
    {c : ℕ → E.Spacetime d} (hc : ∀ n, (c n).time < (c (n + 1)).time ∧
      ‖(c (n + 1)).position - (c n).position‖ < E.eta (c n).time (c (n + 1)).time)
    (hend : ∀ t ∈ E.I, ∃ n, t < (c n).time) {z₀ : E.Spacetime d} (hz₀ : z₀ ∈ below S c) :
    {z ∈ below S c | ¬ z₀ ≤ z}.Finite := by
  have hmono : Monotone c := monotone_nat_of_le_succ fun n => ⟨(hc n).1.le, (hc n).2.le⟩
  obtain ⟨-, N, hN⟩ := hz₀
  -- `z₀` is strictly timelike below `c (N + 1)`
  set M := N + 1
  have hrem : ∀ {s t : ℝ}, s ∈ E.I → t ∈ E.I → s ≤ t → E.rem t ≤ E.rem s := fun hs ht hst => by
    have h1 := eta_eq_rem h hs ht hst
    have h2 := eta_nonneg hs ht hst
    linarith
  have hδ' : ‖(c M).position - z₀.position‖ < E.rem z₀.time - E.rem (c M).time := by
    have h1 := norm_le_of_le h hN
    have h2 := (hc N).2
    rw [eta_eq_rem h (c N).time_mem (c (N + 1)).time_mem (hc N).1.le] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (c M).position (c N).position z₀.position
    linarith
  set δ := E.rem z₀.time - E.rem (c M).time - ‖(c M).position - z₀.position‖ with hδdef
  have hδ : 0 < δ := by linarith
  obtain ⟨T, hT, hTδ⟩ := rem_small h (show 0 < δ / 32 by positivity)
  obtain ⟨K₀, hK₀⟩ := hend T hT
  set K := max K₀ M
  have hKrem : E.rem (c K).time < δ / 8 := by
    have := hrem hT (c K).time_mem (hK₀.le.trans (hmono (le_max_left K₀ M)).1)
    change E.rem (c K).time ≤ _ at this
    linarith
  obtain ⟨t, -, htf, ht⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (c K).position (δ / 4)) (show 0 < δ / 32 by positivity)
  refine (htf.biUnion fun q _ => hfin ⟨(T, q), hT⟩).subset ?_
  rintro z ⟨⟨hzS, n₀, hn₀⟩, hz⟩
  -- the event `z` is not late
  set n := max n₀ K
  have hzn : z ≤ c n := hn₀.trans (hmono (le_max_left _ _))
  have h1 := norm_le_of_le h hzn
  have h2 := norm_le_of_le h (hmono (show M ≤ n from (le_max_right K₀ M).trans (le_max_right _ _)))
  have h3 := norm_le_of_le h (hmono (show K ≤ n from le_max_right _ _))
  have hn0 : 0 ≤ E.rem (c n).time := rem_nonneg
  have hM0 : 0 ≤ E.rem (c M).time := rem_nonneg
  have hzr : δ / 2 < E.rem z.time := by
    by_contra hcon
    push Not at hcon
    have h4 : z₀.time ≤ z.time := by
      by_contra h5
      push Not at h5
      have := hrem z.time_mem z₀.time_mem h5.le
      change E.rem z₀.time ≤ E.rem z.time at this
      have := norm_nonneg ((c M).position - z₀.position)
      linarith
    refine hz ⟨h4, ?_⟩
    have h5 : E.eta z₀.time z.time = E.rem z₀.time - E.rem z.time := eta_eq_rem h z₀.time_mem z.time_mem h4
    rw [h5]
    have h6 : z.position - z₀.position = -((c n).position - z.position)
        + ((c n).position - (c M).position) + ((c M).position - z₀.position) := by abel
    rw [h6]
    have h7 := norm_add₃_le (a := -((c n).position - z.position))
      (b := (c n).position - (c M).position) (c := (c M).position - z₀.position)
    rw [norm_neg] at h7
    linarith
  -- its position is close to that of `c K`
  have hzK : ‖z.position - (c K).position‖ ≤ E.rem z.time + δ / 8 := by
    have h6 : z.position - (c K).position = -((c n).position - z.position)
        + ((c n).position - (c K).position) := by abel
    rw [h6]
    have h7 := norm_add_le (-((c n).position - z.position)) ((c n).position - (c K).position)
    rw [norm_neg] at h7
    linarith
  -- the point `q'` of the segment
  obtain ⟨q', hq1, hq2⟩ : ∃ q', ‖q' - (c K).position‖ ≤ δ / 4 ∧
      ‖z.position - q'‖ ≤ E.rem z.time - δ / 8 := by
    set w := z.position - (c K).position with hw
    rcases le_total ‖w‖ (δ / 4) with h8 | h8
    · exact ⟨z.position, h8, by rw [sub_self, norm_zero]; linarith⟩
    · have hw0 : 0 < ‖w‖ := by linarith
      refine ⟨(c K).position + (δ / 4 / ‖w‖) • w, ?_, ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact (div_mul_cancel₀ _ hw0.ne').le
      · have h9 : z.position - ((c K).position + (δ / 4 / ‖w‖) • w)
            = (1 - δ / 4 / ‖w‖) • w := by
          rw [sub_smul, one_smul, hw]; abel
        have h10 : δ / 4 / ‖w‖ ≤ 1 := (div_le_one hw0).2 h8
        rw [h9, norm_smul, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
          div_mul_cancel₀ _ hw0.ne']
        linarith
  obtain ⟨q, hq, hqq⟩ := mem_iUnion₂.1 (ht (show q' ∈ Metric.closedBall (c K).position (δ / 4) by
    rwa [Metric.mem_closedBall, dist_eq_norm]))
  rw [Metric.mem_ball, dist_eq_norm] at hqq
  refine mem_iUnion₂.2 ⟨q, hq, hzS, ?_⟩
  have hzT : z.time ≤ T := by
    by_contra h5
    push Not at h5
    have := hrem hT z.time_mem h5.le
    change E.rem z.time ≤ _ at this
    linarith
  refine ⟨hzT, ?_⟩
  change ‖q - z.position‖ ≤ E.eta z.time T
  have h11 : E.eta z.time T = E.rem z.time - E.rem T := eta_eq_rem h z.time_mem hT hzT
  have h12 : q - z.position = -(q' - q) + -(z.position - q') := by abel
  rw [h11, h12]
  have := norm_add_le (-(q' - q)) (-(z.position - q'))
  rw [norm_neg, norm_neg] at this
  linarith

/-! ### Volumes -/

variable (E d) in
lemma measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : E.Spacetime d → ℝ × EuclideanSpace ℝ (Fin d)) :=
  MeasurableEmbedding.subtype_coe (measurable_fst measurableSet_I)

/-- The volume of a product. -/
lemma vol_prod {J : Set ℝ} (hJ : MeasurableSet J) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) : E.vol d {p | p.time ∈ J ∧ p.position ∈ B}
      = (∫⁻ s in E.I ∩ J, ENNReal.ofReal (E.a s ^ d)) * volume B := by
  have h1 : Subtype.val '' {p : E.Spacetime d | p.time ∈ J ∧ p.position ∈ B} = (E.I ∩ J) ×ˢ B := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, h3⟩
      rw [← h3]; exact ⟨⟨p.2, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨(t, x), h1⟩, ⟨h2, h3⟩, rfl⟩
  have hIJ := measurableSet_I (E := E).inter hJ
  have hm : AEMeasurable (fun s => ENNReal.ofReal (E.a s ^ d)) (volume.restrict (E.I ∩ J)) :=
    ((((E.lipschitz.continuousOn.mono (inter_subset_left : E.I ∩ J ⊆ _)).pow d).aemeasurable
      hIJ).ennreal_ofReal)
  unfold vol
  refine ((E.measurableEmbedding_val d).comap_apply _ _).trans ?_
  refine (congrArg _ h1).trans ?_
  rw [withDensity_apply _ (hIJ.prod hB),
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have h2 := lintegral_prod_mul (μ := volume.restrict (E.I ∩ J)) (ν := volume.restrict B)
    (f := fun s => ENNReal.ofReal (E.a s ^ d)) (g := fun _ => 1) hm aemeasurable_const
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at h2
  exact h2

lemma measurableSet_past (q : E.Spacetime d) : MeasurableSet (Iic q) := by
  have h1 : Iic q = {p : E.Spacetime d | p.time ≤ q.time} ∩
      {p | ‖q.position - p.position‖ + E.eta q.time p.time ≤ 0} := by
    ext p
    have : E.eta p.time q.time = - E.eta q.time p.time := intervalIntegral.integral_symm _ _
    simp only [mem_Iic, le_def, mem_inter_iff, mem_ofPred_eq, this]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h2 : ContinuousOn (fun t => E.eta q.time t) E.I := by
    intro t ht
    have hop : E.I ∈ 𝓝 t := by
      have : IsOpen E.I :=
        (isOpen_Ioo (a := E.tmin) (b := E.tmax)).preimage continuous_coe_real_ereal
      exact this.mem_nhds ht
    have := intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_inv q.2 ht)
      (continuousOn_inv.stronglyMeasurableAtFilter
        ((isOpen_Ioo (a := E.tmin) (b := E.tmax)).preimage continuous_coe_real_ereal) t ht)
      (continuousOn_inv.continuousAt hop)
    exact this.continuousAt.continuousWithinAt
  have h3 : Measurable fun p : E.Spacetime d => E.eta q.time p.time := by
    have h4 : Measurable (fun t : E.I => E.eta q.time t) :=
      (continuousOn_iff_continuous_domRestrict.1 h2).measurable
    have h5 : Measurable fun p : E.Spacetime d => (⟨p.time, p.time_mem⟩ : E.I) :=
      Measurable.subtype_mk measurable_time
    generalize E.eta q.time = f at h4 ⊢
    have h6 := h4.comp h5
    exact h6
  have h6 : Measurable fun p : E.Spacetime d => ‖q.position - p.position‖ :=
    (measurable_const.sub measurable_position).norm
  have h7 : MeasurableSet {p : E.Spacetime d | p.time ≤ q.time} :=
    measurableSet_le measurable_time measurable_const
  have h8 : MeasurableSet {p : E.Spacetime d | ‖q.position - p.position‖ + E.eta q.time p.time ≤ 0} :=
    measurableSet_le (h6.add h3) measurable_const
  rw [h1]
  exact h7.inter h8

/-- Countably many pasts cover the spacetime. -/
lemma exists_cover : ∃ Q : Set (E.Spacetime d), Q.Countable ∧ ∀ p, ∃ q ∈ Q, p ≤ q := by
  obtain ⟨D, hD1, hD2⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  refine ⟨{p | p.time ∈ range ((↑) : ℚ → ℝ) ∧ p.position ∈ D}, ?_, fun p => ?_⟩
  · refine (((countable_range ((↑) : ℚ → ℝ)).prod hD1).preimage
      (f := (Subtype.val : E.Spacetime d → _)) Subtype.val_injective).mono fun p hp => hp
  · obtain ⟨t, h1, h2⟩ := exists_later p.2
    obtain ⟨y, hy, hyD⟩ := hD2.exists_dist_lt p.position (eta_pos p.2 h1 h2)
    refine ⟨⟨(t, y), h1⟩, ⟨⟨t, rfl⟩, hy⟩, h2.le, ?_⟩
    change ‖y - p.position‖ ≤ E.eta p.time t
    rw [dist_comm, dist_eq_norm] at hyD
    exact hyD.le

/-- `V` is finite when causal pasts have finite volume. -/
lemma V_lt_top (hE : E.FinitePasts d) {t : ℝ} (ht : t ∈ E.I) : E.V d t < ∞ := by
  obtain ⟨t', h1, h2⟩ := exists_later ht
  have hη := eta_pos ht h1 h2
  let q : E.Spacetime d := ⟨((t' : ℝ), 0), h1⟩
  have h3 : {p : E.Spacetime d | p.time ∈ Iic t ∧ p.position ∈ Metric.ball 0 (E.eta t t')}
      ⊆ Iic q := by
    rintro p ⟨hp1, hp2⟩
    have hp1 : p.time ≤ t := hp1
    refine ⟨hp1.trans h2.le, ?_⟩
    change ‖0 - p.position‖ ≤ E.eta p.time t'
    rw [zero_sub, norm_neg]
    rw [mem_ball_zero_iff] at hp2
    have h4 : E.eta p.time t + E.eta t t' = E.eta p.time t' := eta_add p.2 ht h1
    have := eta_nonneg p.2 ht hp1
    change 0 ≤ E.eta p.time t at this
    linarith
  have h4 := (measure_mono h3).trans_lt (hE q)
  rw [vol_prod measurableSet_Iic measurableSet_ball] at h4
  exact ENNReal.lt_top_of_mul_ne_top_left h4.ne (Metric.measure_ball_pos volume _ hη).ne'

/-- A cylinder that reaches the end of time has infinite volume, and more precisely it contains
sets of finite and arbitrarily large volume. -/
lemma cylinder_volume (hE : E.FinitePasts d) (hV : E.InfiniteVolume d) {τ : ℝ} (hτ : τ ∈ E.I)
    (q : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) : ∃ B : ℕ → Set (E.Spacetime d),
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ E.cylinder d τ q r) ∧ (∀ j, E.vol d (B j) < ∞) ∧
      Tendsto (fun j => E.vol d (B j)) atTop (𝓝 ∞) := by
  obtain ⟨T, hT1, hT2, hT3⟩ := E.exists_times
  have hb0 : volume (Metric.ball q r) ≠ 0 := (Metric.measure_ball_pos volume _ hr).ne'
  have hle : ∀ j, (∫⁻ s in E.I ∩ Ioc τ (T j), ENNReal.ofReal (E.a s ^ d)) ≤ E.V d (T j) := fun j =>
    lintegral_mono_set (inter_subset_inter_right _ fun u hu => hu.2)
  refine ⟨fun j => {p | p.time ∈ Ioc τ (T j) ∧ p.position ∈ Metric.ball q r}, fun j =>
    (measurable_time measurableSet_Ioc).inter (measurable_position measurableSet_ball),
    fun j p hp => ⟨hp.1.1, hp.2⟩, fun j => ?_, ?_⟩
  · rw [vol_prod measurableSet_Ioc measurableSet_ball]
    exact ENNReal.mul_lt_top ((hle j).trans_lt (V_lt_top hE (hT2 j))) measure_ball_lt_top
  · simp only [vol_prod measurableSet_Ioc measurableSet_ball]
    rw [← ENNReal.top_mul hb0]
    refine ENNReal.Tendsto.mul_const ?_ (Or.inl ENNReal.top_ne_zero)
    have h1 : Tendsto (fun j => E.V d (T j)) atTop (𝓝 ∞) := by
      have hm : Monotone fun j => E.V d (T j) := fun i j hij =>
        lintegral_mono_set (inter_subset_inter_right _ (Iic_subset_Iic.2 (hT1 hij)))
      have h2 : ⨆ j, E.V d (T j) = ∞ := by
        refine top_le_iff.1 (hV.symm.le.trans (iSup₂_le fun t ht => ?_))
        obtain ⟨j, hj⟩ := hT3 t ht
        exact (lintegral_mono_set (inter_subset_inter_right _ (Iic_subset_Iic.2 hj.le))).trans
          (le_iSup (fun j => E.V d (T j)) j)
      exact h2 ▸ tendsto_atTop_iSup hm
    have hτV := V_lt_top hE hτ
    have h3 : ∀ j, E.V d (T j) - E.V d τ
        ≤ ∫⁻ s in E.I ∩ Ioc τ (T j), ENNReal.ofReal (E.a s ^ d) := by
      intro j
      rw [tsub_le_iff_left]
      refine (lintegral_mono_set (t := (E.I ∩ Iic τ) ∪ (E.I ∩ Ioc τ (T j))) ?_).trans
        (lintegral_union_le _ _ _)
      rintro u ⟨hu1, hu2⟩
      rcases le_or_gt u τ with h | h
      · exact Or.inl ⟨hu1, h⟩
      · exact Or.inr ⟨hu1, h, hu2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds h3 fun _ => le_top
    have := ENNReal.Tendsto.sub h1 (tendsto_const_nhds (x := E.V d τ)) (Or.inr hτV.ne)
    rwa [ENNReal.top_sub hτV.ne] at this

end Expansion

open Expansion

/-! ### The theorem -/

/-- Almost surely the points in the past of every event are finitely many. -/
lemma ae_finite_past {E : Expansion} {d : ℕ} (hE : E.FinitePasts d) {Ω : Type*} [MeasurableSpace Ω]
    {Pr : Measure Ω} [IsProbabilityMeasure Pr] {X : Ω → Set (E.Spacetime d)}
    (hX : IsPoissonProcess (E.vol d) Pr X) :
    ∀ᵐ ω ∂Pr, (X ω).Countable ∧ ∀ q, (X ω ∩ Iic q).Finite := by
  obtain ⟨Q, hQ1, hQ2⟩ := exists_cover (E := E) (d := d)
  filter_upwards [(ae_ball_iff hQ1).2 fun q _ => hX.ae_finite (measurableSet_past q) (hE q)]
    with ω hω
  refine ⟨(hQ1.biUnion fun q hq => (hω q hq).countable).mono fun p hp => ?_, fun q => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := hQ2 p
    exact mem_iUnion₂.2 ⟨q, hq, hp, hpq⟩
  · obtain ⟨q', hq', h⟩ := hQ2 q
    exact (hω q' hq').subset (inter_subset_inter_right _ (Iic_subset_Iic.2 h))

/-- **Theorem B (2).** -/
theorem theoremB2 : TheoremB2.{u} := by
  intro d _ E hE hH hV Ω _ Pr _ X hX
  -- every cylinder up to the end of time contains points
  obtain ⟨D, hD1, hD2⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have hcyl : ∀ᵐ ω ∂Pr, ∀ t : ℚ, ∀ q ∈ D, ∀ r : ℚ, (t : ℝ) ∈ E.I → (0 : ℝ) < r →
      (X ω ∩ E.cylinder d t q r).Infinite := by
    refine ae_all_iff.2 fun t => (ae_ball_iff hD1).2 fun q _ => ae_all_iff.2 fun r => ?_
    by_cases ht : (t : ℝ) ∈ E.I
    · by_cases hr : (0 : ℝ) < r
      · obtain ⟨B, h1, h2, h3, h4⟩ := cylinder_volume hE hV ht q hr
        filter_upwards [hX.ae_infinite h1 h2 h3 h4] with ω hω _ _ using hω
      · exact Eventually.of_forall fun _ _ h => absurd h hr
    · exact Eventually.of_forall fun _ h => absurd h ht
  filter_upwards [hcyl, ae_finite_past hE hX] with ω h1 ⟨h2, h3⟩
  have hinf : ∀ τ ∈ E.I, ∀ q, ∀ r > 0, (X ω ∩ E.cylinder d τ q r).Nonempty := by
    intro τ hτ q r hr
    obtain ⟨t, ht1, ht2⟩ := exists_later hτ
    obtain ⟨q', hq', hqq⟩ := hD2.exists_dist_lt q (half_pos hr)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (half_pos hr)
    refine (h1 t q' hq' s ht1 hs1).nonempty.mono (inter_subset_inter_right _ fun p hp => ?_)
    refine ⟨ht2.trans hp.1, ?_⟩
    have h4 := Metric.mem_ball.1 hp.2
    have h5 := dist_triangle p.position q' q
    rw [dist_comm q' q] at h5
    exact Metric.mem_ball.2 (by linarith)
  have : Countable (X ω) := h2.to_subtype
  have : Nonempty (X ω) := by
    obtain ⟨t, ht⟩ := E.nonempty
    obtain ⟨p, hp, -⟩ := hinf t ht 0 1 one_pos
    exact ⟨⟨p, hp⟩⟩
  have : MeasurableSingletonClass (E.Spacetime d) :=
    inferInstanceAs (MeasurableSingletonClass (Subtype _))
  have hf : ∀ x : X ω, (Iic x).Finite := fun x =>
    ((h3 x).preimage (f := ((↑) : X ω → E.Spacetime d)) Subtype.val_injective.injOn).subset
      fun y hy => ⟨y.2, hy⟩
  choose c hc1 hc2 hc3 hc4 using fun x : X ω => exists_chain hinf x.2
  have hcinj : ∀ x, StrictMono fun n => (c x n).time := fun x =>
    strictMono_nat_of_lt_succ fun n => (hc3 x n).1
  refine assembly hf (ι := X ω) (fun x => ((↑) : X ω → E.Spacetime d) ⁻¹' below (X ω) (c x))
    (fun x => ?_) (fun x => ?_) ?_ fun x z hz => ?_
  · refine infinite_of_injective_forall_mem (f := fun n : ℕ => (⟨c x n, hc2 x n⟩ : X ω)) ?_
      fun n => ⟨hc2 x n, n, le_rfl⟩
    intro m n hmn
    exact (hcinj x).injective (congrArg (fun p : X ω => (p : E.Spacetime d).time) hmn)
  · rintro y z hzy ⟨-, n, hn⟩
    exact ⟨z.2, n, le_trans (show (z : E.Spacetime d) ≤ y from hzy) hn⟩
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, x.2, 0, ?_⟩
    rw [hc1]
  · refine ((finite_incomparable hH h3 (hc3 x) (hc4 x) hz).preimage
      (f := ((↑) : X ω → E.Spacetime d)) Subtype.val_injective.injOn).subset ?_
    rintro y ⟨hy1, -, hy2⟩
    exact ⟨hy1, hy2⟩

end UniverseBirth
