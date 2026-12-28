/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Supersolution.CeilingInstance

/-!
# The ceiling satisfies the hypotheses of `ceil_step`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

variable {d : ℕ}

open Mink

namespace Cfg

namespace Reg

variable {C : Cfg d} (T : C.Reg)

/-- The large number of `ceil_step`. -/
noncomputable def Λ (_ : C.Reg) : ℝ := C.J ^ (12 * C.k + 40)

/-- Where the ceiling matters. -/
def A : Set (Mink d) := {z | z ∈ T.H ∧ C.U.v z.t ≤ T.vb ∧ T.γ / 2 < C.W z}
/-- Above the ceiling. -/
def 𝒯 : Set (Mink d) := {z | 1 - T.γ / 2 < T.V z} ∪ {z | T.vb < C.U.v z.t}
/-- Below the ceiling. -/
def D : Set (Mink d) := {z | z ∈ T.H ∧ C.U.v z.t ≤ T.vb ∧ C.W z ≤ 1}
/-- The neighbourhood. -/
noncomputable def Nb : Set (Mink d) := Metric.cthickening (1 / T.Λ) T.A

lemma pow_le_Λ {m : ℕ} (h : m ≤ 12 * C.k + 40) : C.J ^ m ≤ T.Λ := C.pow_le h
lemma Λ_pos : 0 < T.Λ := pow_pos C.J0 _
lemma one_le_Λ : 1 ≤ T.Λ := one_le_pow₀ (by linarith [C.J2])

lemma contV : Continuous fun z : Mink d => C.U.v z.t := C.U.v_continuous.comp continuous_fst

lemma measV : Measurable fun z : Mink d => C.U.v z.t := contV.measurable

lemma V_eq_of {z : Mink d} (hz : z ∈ T.H) (hv : C.U.v z.t ≤ T.vb) : T.V z = C.W z - T.γ / 2 :=
  T.V_eq hz (hv.trans_lt T.vb_lt)

lemma A_eq : T.A = T.H ∩ {z | C.U.v z.t ≤ T.vb} ∩ {z | 0 < T.V z} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change 0 < T.V z; rw [T.V_eq_of h1 h2]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change 0 < T.V z at h3; rw [T.V_eq_of h1 h2] at h3; linarith

lemma D_eq : T.D = T.H ∩ {z | C.U.v z.t ≤ T.vb} ∩ {z | T.V z ≤ 1 - T.γ / 2} := by
  ext z; constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; change T.V z ≤ _; rw [T.V_eq_of h1 h2]; linarith
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; change T.V z ≤ _ at h3; rw [T.V_eq_of h1 h2] at h3; linarith

lemma meas_vb : MeasurableSet {z : Mink d | C.U.v z.t ≤ T.vb} := measurableSet_le measV measurable_const

lemma measA : MeasurableSet T.A := by
  rw [A_eq]; exact (T.openH.measurableSet.inter T.meas_vb).inter (measurableSet_lt measurable_const T.V_meas)

lemma measD : MeasurableSet T.D := by
  rw [D_eq]; exact (T.openH.measurableSet.inter T.meas_vb).inter (measurableSet_le T.V_meas measurable_const)

lemma A_sub_s : T.A ⊆ C.s := fun z hz => T.hs z hz.1 hz.2.1
lemma D_sub_s : T.D ⊆ C.s := fun z hz => T.hs z hz.1 hz.2.1

section Near

variable (hρ : 4 / T.Λ ≤ T.ρ)
include hρ

lemma near {c : Mink d} (hc : c ∈ T.Nb) {z : Mink d} (hz : ‖z‖ ≤ 2 / T.Λ) : c + z ∈ T.H ∩ C.s := by
  have h1 : (1 : ℝ) / T.Λ < 2 / T.Λ := div_lt_div_of_pos_right one_lt_two T.Λ_pos
  obtain ⟨a, ha, h2⟩ := Metric.mem_thickening_iff.1
    (Metric.cthickening_subset_thickening' (by have := T.Λ_pos; positivity) h1 _ hc)
  refine T.margin a ha.1 ha.2.1 ha.2.2 _ (le_trans ?_ hρ)
  rw [dist_eq_norm] at h2
  have e : c + z - a = (c - a) + z := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have : 4 / T.Λ = 2 / T.Λ + 2 / T.Λ := by ring
  linarith

lemma near' {c : Mink d} (hc : c ∈ T.Nb) : c ∈ T.H ∩ C.s := by
  have := T.near hρ hc (z := 0) (by rw [norm_zero]; have := T.Λ_pos; positivity)
  rwa [add_zero] at this

lemma nhds_s {c : Mink d} (hc : c ∈ T.Nb) : C.s ∈ 𝓝 c := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds c (ε := 2 / T.Λ) (by have := T.Λ_pos; positivity)) ?_
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have := (T.near hρ hc hz.le).2
  rwa [add_sub_cancel] at this

end Near

lemma E_eq (z : Mink d) : Real.exp (C.U.v z.t) = Real.exp C.y * C.E z := by
  rw [E, ← Real.exp_add]; congr 1; ring

lemma continuous_ϱ : Continuous C.ϱ := by
  have hL : 0 ≤ C.U.Lg := by
    have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this
  have hg : LipschitzWith (Real.toNNReal C.U.Lg) C.U.g := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact C.U.g_lip a b
  exact (hg.continuous.comp continuous_fst).mul
    (Real.continuous_exp.comp (C.U.v_continuous.comp continuous_fst))

lemma ϱ_eq (z : Mink d) : C.ϱ z = Real.exp C.y * (C.U.g z.t * C.E z) := by
  rw [ϱ, E_eq]; ring

lemma gE_le {z : Mink d} (hz : z ∈ C.s) : C.U.g z.t * C.E z ≤ C.J ^ (C.k + 1) :=
  C.g_mul_le _ (Real.exp_pos _).le (C.E_le z hz)

lemma dens (S : Set (Mink d)) (hS : MeasurableSet S) (hs : S ⊆ C.s) :
    C.U.μ S = ∫⁻ z in S, ENNReal.ofReal (C.ϱ z) := C.U.dens S hS fun z hz => C.after z (hs hz)

lemma μD_le : C.U.μ T.D ≤ ENNReal.ofReal (T.Λ * Real.exp C.y) := by
  rw [dens _ T.measD T.D_sub_s]
  have hJ := C.J0
  calc ∫⁻ z in T.D, ENNReal.ofReal (C.ϱ z) ≤ ∫⁻ _ in T.D, ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) := by
        refine setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal ?_
        rw [ϱ_eq]; exact mul_le_mul_of_nonneg_left (gE_le (T.D_sub_s hz)) (Real.exp_pos _).le
    _ = ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) * volume T.D := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp C.y * C.J ^ (C.k + 1)) * ENNReal.ofReal (C.J ^ C.k) := by
        gcongr; exact (measure_mono T.D_sub_s).trans T.vol
    _ = ENNReal.ofReal (C.J ^ (C.k + 1 + C.k) * Real.exp C.y) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [pow_add]; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (T.pow_le_Λ (by omega)) (Real.exp_pos _).le)

lemma continuousOn_W' : ContinuousOn (fun z => C.σ z) {z : Mink d | C.U.v z.t < C.v₁} ∧
    ContinuousOn (fun z => C.p z) {z : Mink d | C.U.v z.t < C.v₁} := by
  have cg : Continuous fun z : Mink d => C.U.g z.t := by
    have hL : 0 ≤ C.U.Lg := by
      have := (abs_nonneg _).trans (C.U.g_lip 1 0); simpa using this
    have hg : LipschitzWith (Real.toNNReal C.U.Lg) C.U.g := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.coe_toNNReal _ hL, Real.dist_eq, Real.dist_eq]; exact C.U.g_lip a b
    exact hg.continuous.comp continuous_fst
  have cf : ContinuousOn C.f {z : Mink d | C.U.v z.t < C.v₁} := fun z hz =>
    (dv_comp (C.U.deriv_v z.t) (C.good.df _ hz z.x)).continuousAt.continuousWithinAt
  have cfv : ContinuousOn C.fv {z : Mink d | C.U.v z.t < C.v₁} := fun z hz =>
    (dv_comp (C.U.deriv_v z.t) (C.good.dfv _ hz z.x)).continuousAt.continuousWithinAt
  have cG : ContinuousOn C.G {z : Mink d | C.U.v z.t < C.v₁} := fun z hz =>
    (dV_comp (C.U.deriv_v z.t) (C.good.dG _ hz z.x)).continuousAt.continuousWithinAt
  have cN : ContinuousOn C.N {z : Mink d | C.U.v z.t < C.v₁} := cf.sub cfv
  have cQ : ContinuousOn C.Q {z : Mink d | C.U.v z.t < C.v₁} :=
    (cN.pow 2).sub (((cg.inv₀ fun z => (C.g_pos _).ne').pow 2).continuousOn.mul (cG.norm.pow 2))
  have cs := cQ.sqrt
  exact ⟨((continuousOn_W.mul cg.continuousOn).mul cs).mul (cf.inv₀ fun z hz => (C.f_pos' hz).ne'),
    ((cg.continuousOn.mul cs).inv₀ fun z hz =>
      (mul_pos (C.g_pos _) (Real.sqrt_pos.2 (C.Q_pos hz))).ne').smul cG⟩

lemma measurable_ind' {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Mink d → E}
    (hf : ContinuousOn f {z : Mink d | C.U.v z.t < C.v₁}) :
    Measurable ({z : Mink d | C.U.v z.t < C.v₁}.indicator f) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : E)) continuousOn_const isOpen_dom.measurableSet
  exact (piecewise_eq_indicator (s := {z : Mink d | C.U.v z.t < C.v₁}) (f := f)) ▸ h

/-- The bounds on the slope. -/
lemma σ_bd {z : Mink d} (hz : z ∈ C.s) : (C.J ^ (2 * C.k + 2))⁻¹ ≤ C.σ z ∧ C.σ z ≤ C.J ^ (2 * C.k + 2) ∧
    lf (C.p z) ≤ C.J ^ 2 := by
  have hv := C.lt z hz
  obtain ⟨h1, h2, h3, h4⟩ := C.bounds' hv
  have hf := C.f_pos hz
  have hQ := C.Q_pos hv
  have hg := C.g_pos z.t
  have hJ := C.J0
  have hJ2 := C.J2
  have s1 : C.f z / 2 ≤ √(C.Q z) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hf 2])
  have s2 : √(C.Q z) ≤ 2 * C.f z := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [pow_pos hf 2]⟩
  have hW := C.W_pos hv
  have e : C.σ z = C.W z * C.U.g z.t * (√(C.Q z) * (C.f z)⁻¹) := by rw [σ]; ring
  have r1 : 1 / 2 ≤ √(C.Q z) * (C.f z)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hf]; linarith
  have r2 : √(C.Q z) * (C.f z)⁻¹ ≤ 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hf]; exact s2
  have p1 : 0 < C.J ^ C.k := by positivity
  have fi1 : (C.J ^ C.k)⁻¹ ≤ (C.f z)⁻¹ := inv_anti₀ hf (C.f_le z hz)
  have fi2 : (C.f z)⁻¹ ≤ C.J ^ C.k := inv_le_of_inv_le₀ p1 (C.f_ge z hz)
  have W1 : (C.J ^ C.k)⁻¹ * (C.J ^ C.k)⁻¹ ≤ C.W z := mul_le_mul (C.E_ge z hz) fi1 (by positivity) (Real.exp_pos _).le
  have W2 : C.W z ≤ C.J ^ C.k * C.J ^ C.k := mul_le_mul (C.E_le z hz) fi2 (inv_pos.2 hf).le p1.le
  have g1 : C.J⁻¹ ≤ C.U.g z.t := (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)
  have g2 : C.U.g z.t ≤ C.J := (C.U.g_le _).trans C.g₁J
  have eJ : C.J ^ (2 * C.k + 2) = C.J ^ C.k * C.J ^ C.k * C.J * C.J := by ring
  have hJ' : C.J⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos hJ2
  refine ⟨?_, ?_, ?_⟩
  · rw [e, eJ, mul_inv, mul_inv, mul_inv]
    exact mul_le_mul (mul_le_mul W1 g1 (by positivity) hW.le) (hJ'.trans r1) (by positivity) (by positivity)
  · rw [e, eJ]
    exact mul_le_mul (mul_le_mul W2 g2 hg.le (by positivity)) (r2.trans hJ2) (by positivity) (by positivity)
  · rw [C.lf_p hv, div_le_iff₀ (Real.sqrt_pos.2 hQ)]
    have : C.J ^ 2 * (C.f z / 2) ≤ C.J ^ 2 * √(C.Q z) := by gcongr
    have : 4 ≤ C.J ^ 2 := by nlinarith
    nlinarith

/-- The weak divergence of the field. -/
lemma div (hρ : 4 / T.Λ ≤ T.ρ) (f : Mink d → ℝ) (f' : Mink d → Mink d →L[ℝ] ℝ) (a b : ℝ)
    (hf : Tame f f' a b) (hN : ∀ z, f z ≠ 0 → z ∈ T.Nb) :
    1 / T.Λ * ∫ c in T.Nb, C.ϱ c * f c ≤ ∫ c in T.Nb, C.ϱ c / C.σ c * f' c (boost (C.p c) (time 1)) := by
  obtain ⟨m, hm⟩ := C.exists_pb_Y
  have hΛ := T.Λ_pos
  have hNs : T.Nb ⊆ C.s := fun z hz => (T.near' hρ hz).2
  have hNm : MeasurableSet T.Nb := Metric.isClosed_cthickening.measurableSet
  have hNb : Bornology.IsBounded T.Nb := by
    refine (Metric.isBounded_closedBall (x := (0 : Mink d)) (r := T.R)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact T.bdd z (hNs hz)
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => (hf.deriv z).continuousAt
  have hqc : Continuous fun z => C.ϱ z / Real.exp C.y / T.Λ := (continuous_ϱ.div_const _).div_const _
  have hq : IntegrableOn (fun z => C.ϱ z / Real.exp C.y / T.Λ * f z) T.Nb :=
    ((hqc.mul hfc).continuousOn.integrableOn_compact hNb.isCompact_closure).mono_set subset_closure
  have key := weak_div hf hN hNm hNb (fun z hz => T.nhds_s hρ hz) (hm.lip C.J2) (fun z hz => hm.1 z (hNs hz)) hq
    (by
      filter_upwards [C.ae_div] with z hz hzN
      have hzs := hNs hzN
      obtain ⟨α, G₀, a₁, L₁, h1, h2, h3⟩ := hz (C.lt z hzs)
      refine ⟨α, G₀, a₁, L₁, h1, h2, h3.trans ?_⟩
      have hg := C.g_pos z.t
      have hJ := C.J0
      have e : C.ϱ z / Real.exp C.y / T.Λ = C.U.g z.t * (C.E z / T.Λ) := by
        rw [ϱ_eq]; have := Real.exp_pos C.y; field_simp
      rw [e]
      have h4 : C.E z / T.Λ ≤ C.F.S (C.U.v z.t) z.x / 8 := by
        rw [div_le_iff₀ hΛ]
        have p1 : 0 < C.J ^ C.k := by positivity
        have h5 : C.J ^ (2 * C.k + 3) ≤ T.Λ := T.pow_le_Λ (by omega)
        have h6 : 8 * (C.J ^ C.k * C.J ^ C.k) ≤ C.J ^ (2 * C.k + 3) := by
          have : (8 : ℝ) ≤ C.J ^ 3 := by have := pow_le_pow_left₀ (by norm_num) C.J2 3; norm_num at this; exact this
          have e : C.J ^ (2 * C.k + 3) = C.J ^ 3 * (C.J ^ C.k * C.J ^ C.k) := by ring
          rw [e]; gcongr
        have h7 := C.E_le z hzs
        have h8 := C.S_ge z hzs
        change C.E z ≤ _ at h7
        calc C.E z ≤ C.J ^ C.k := h7
          _ = (C.J ^ C.k)⁻¹ / 8 * (8 * (C.J ^ C.k * C.J ^ C.k)) := by field_simp
          _ ≤ C.F.S (C.U.v z.t) z.x / 8 * T.Λ :=
            mul_le_mul (by linarith) (h6.trans h5) (by positivity)
              (div_nonneg (C.good.S_nonneg _ (C.lt z hzs) _) (by norm_num))
      have := mul_le_mul_of_nonneg_left h4 hg.le
      have e2 : C.U.g z.t * C.F.S (C.U.v z.t) z.x / 8 = C.U.g z.t * (C.F.S (C.U.v z.t) z.x / 8) := by ring
      rw [e2]; exact neg_le_neg this)
  have hy := Real.exp_pos C.y
  have k1 : ∫ c in T.Nb, C.ϱ c / C.σ c * f' c (boost (C.p c) (time 1)) =
      Real.exp C.y * ∫ z in T.Nb, f' z (C.Y z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z hz => ?_
    have h := C.field_eq (C.lt z (hNs hz))
    calc _ = f' z ((C.ϱ z / C.σ z) • boost (C.p z) (time 1)) := by rw [map_smul, smul_eq_mul]
      _ = _ := by rw [h, map_smul, smul_eq_mul]
  have k2 : 1 / T.Λ * ∫ c in T.Nb, C.ϱ c * f c =
      Real.exp C.y * ∫ z in T.Nb, C.ϱ z / Real.exp C.y / T.Λ * f z := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hNm fun z _ => ?_
    field_simp
  rw [k1, k2]
  exact mul_le_mul_of_nonneg_left key hy.le

/-- **The ceiling.** -/
noncomputable def ceil (hρ : 4 / T.Λ ≤ T.ρ) : Ceil d T.Λ (Real.exp C.y) where
  U := T.V
  U' := C.W'
  μ := C.U.μ
  A := T.A
  N := T.Nb
  𝒯 := T.𝒯
  D := T.D
  ϱ := C.ϱ
  σ := {z : Mink d | C.U.v z.t < C.v₁}.indicator C.σ
  p := {z : Mink d | C.U.v z.t < C.v₁}.indicator C.p
  rA := T.R
  monoU := T.V_mono
  measU := T.V_meas
  meas𝒯 := (measurableSet_lt measurable_const T.V_meas).union (measurableSet_lt measurable_const measV)
  upper𝒯 := fun z w hzw hz => by
    have ht : z.t ≤ w.t := by
      have h : ‖w.x - z.x‖ ≤ w.t - z.t := hzw
      linarith [norm_nonneg (w.x - z.x)]
    rcases hz with hz | hz
    · exact Or.inl (lt_of_lt_of_le hz (T.V_mono hzw))
    · exact Or.inr (lt_of_lt_of_le hz (C.U.v_strictMono.monotone ht))
  measA := T.measA
  volA := ((measure_mono T.A_sub_s).trans T.vol).trans (ENNReal.ofReal_le_ofReal (T.pow_le_Λ (by omega)))
  rA_nonneg := T.R_nonneg
  rA_le := T.R_le.trans (T.pow_le_Λ (by omega))
  A_bdd := fun z hz => T.bdd z (T.A_sub_s hz)
  sect := ENNReal.toReal_le_of_le_ofReal T.Λ_pos.le
    (T.sect.trans (ENNReal.ofReal_le_ofReal (T.pow_le_Λ (by omega))))
  measN := Metric.isClosed_cthickening.measurableSet
  N_bdd := fun z hz => (T.bdd z (T.near' hρ hz).2).trans (by linarith)
  thick := fun v hv c hc => Metric.mem_cthickening_of_dist_le c v _ _ hv (by
    rw [dist_eq_norm, norm_sub_rev]; exact hc)
  measD := T.measD
  A_sub := fun z hz => ⟨hz.1.1, hz.1.2.1, by
    have h : ¬ (1 - T.γ / 2 < T.V z) := fun h => hz.2 (Or.inl h)
    rw [T.V_eq_of hz.1.1 hz.1.2.1] at h; linarith⟩
  D_disj := Set.disjoint_left.2 fun z hz h => by
    rcases h with h | h
    · change 1 - T.γ / 2 < T.V z at h
      rw [T.V_eq_of hz.1 hz.2.1] at h; linarith [hz.2.2]
    · exact absurd hz.2.1 (not_le.2 h)
  U_le := fun z hz => by
    have h : ¬ (1 - T.γ / 2 < T.V z) := fun h => hz (Or.inl h)
    linarith [T.γ_pos]
  hA := fun z hz h => by
    have h1 : C.U.v z.t ≤ T.vb := not_lt.1 fun h => hz (Or.inr h)
    have h2 : 0 < T.V z := lt_trans (by have := T.Λ_pos; positivity) h
    have h3 : z ∈ T.H := by
      by_contra h3
      rw [V, ite_eq_right h3] at h2; linarith [T.γ_pos]
    refine ⟨h3, h1, ?_⟩
    rw [T.V_eq_of h3 h1] at h2; linarith
  hμ := C.U.ac
  μD := T.μD_le
  ϱ_meas := continuous_ϱ.measurable
  σ_meas := measurable_ind' continuousOn_W'.1
  p_meas := measurable_ind' continuousOn_W'.2
  dens := fun S hS h => dens S hS fun z hz => by
    obtain ⟨c, hc, h1⟩ := h z hz
    have := (T.near hρ hc (z := z - c) (h1.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    rwa [add_sub_cancel] at this
  ϱ_ge := fun c hc => by
    have hs := (T.near' hρ hc).2
    have hJ := C.J0
    rw [ϱ_eq, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have g1 : C.J⁻¹ ≤ C.U.g c.t := (inv_le_of_inv_le₀ C.U.g₀_pos C.g₀J).trans (C.U.g_ge _)
    have h1 := mul_le_mul g1 (C.E_ge c hs) (by positivity) (C.g_pos _).le
    refine le_trans ?_ h1
    rw [← mul_inv, ← pow_succ']
    exact inv_anti₀ (by positivity) (T.pow_le_Λ (by omega))
  ϱ_le := fun c hc => by
    rw [ϱ_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right ((gE_le (T.near' hρ hc).2).trans (T.pow_le_Λ (by omega)))
      (Real.exp_pos _).le
  ϱ_lip := fun c hc z hz => by
    have h1 := (T.near' hρ hc).2
    have h2 := (T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    have h3 := (C.pb_g.mul C.pb_E C.J2).2 _ h2 _ h1
    rw [ϱ_eq, ϱ_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [Real.norm_eq_abs, add_sub_cancel_left] at h3
    have h4 : C.J ^ (1 + (C.k + 1) + 1) ≤ T.Λ := T.pow_le_Λ (by omega)
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg z)
    have h6 := mul_le_mul_of_nonneg_left (h3.trans h5) (Real.exp_pos C.y).le
    linarith
  σ_ge := fun c hc => by
    have hs := (T.near' hρ hc).2
    have hJ := C.J0
    rw [indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from C.lt c hs), one_div]
    exact (inv_anti₀ (by positivity) (T.pow_le_Λ (by omega))).trans (σ_bd hs).1
  σ_le := fun c hc => by
    have hs := (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from C.lt c hs)]
    exact (σ_bd hs).2.1.trans (T.pow_le_Λ (by omega))
  p_le := fun c hc => by
    have hs := (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from C.lt c hs)]
    exact (σ_bd hs).2.2.trans (T.pow_le_Λ (by omega))
  deriv := fun c hc z hz => by
    have h2 := T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))
    have hv := C.lt _ h2.2
    refine ((C.hasDeriv_W hv).sub_const (T.γ / 2)).congr_of_eventuallyEq ?_
    filter_upwards [(T.openH.inter isOpen_dom).mem_nhds (show c + z ∈ T.H ∩ _ from ⟨h2.1, hv⟩)] with w hw
    exact T.V_eq hw.1 hw.2
  deriv_lip := fun c hc z hz => by
    have h1 := (T.near' hρ hc).2
    have h2 := (T.near hρ hc (z := z) (hz.trans (by
      have := T.Λ_pos; exact div_le_div_of_nonneg_right one_le_two this.le))).2
    have h3 := C.pb_W'.2 _ h2 _ h1
    rw [add_sub_cancel_left] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (T.pow_le_Λ (by omega)) (norm_nonneg _))
  grad := fun c hc z => by
    have hv := C.lt c (T.near' hρ hc).2
    rw [indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from hv),
      indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from hv)]
    exact C.grad hv z
  div := fun f f' a b hf hN => by
    refine (T.div hρ f f' a b hf hN).trans (le_of_eq ?_)
    refine setIntegral_congr_fun Metric.isClosed_cthickening.measurableSet fun c hc => ?_
    have hv := C.lt c (T.near' hρ hc).2
    simp only [indicator_of_mem (show c ∈ {z : Mink d | C.U.v z.t < C.v₁} from hv)]

end Reg

end Cfg

end UniverseBirth
