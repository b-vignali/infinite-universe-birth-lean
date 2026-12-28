/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.Birth.CeilingAtScale
public import UniverseBirth.Threshold.NoBirth.SmallDerivatives

/-!
# A ceiling at one scale, with errors of the second order

As in `Birth/CeilingAtScale.lean`, for a kernel part `kp` that satisfies `Jet.Fine` near the region only. The levels
go from `Y - (n + 6) log J` to `Y + (n + 6) log J`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

open Stat (reg bx isOpen_reg upper_reg convex_bx withMeasure)

variable {d : ℕ}

lemma exists_withMeasure {C : JCfg d} (T : C.Reg) (hρ : 4 / T.Λ ≤ T.ρ) (ν : Measure (Mink d))
    (hW : ∀ A ⊆ C.s, MeasurableSet A → ν A = C.U.μ A) (hν : ν ≪ volume) :
    ∃ S : Ceil d T.Λ (Real.exp C.y), S.μ = ν ∧ S.D = T.D ∧ S.U = T.V :=
  ⟨withMeasure (T.ceil hρ) ν C.s hW T.D_sub_s (fun c hc z hz => by
    have h := (T.near hρ hc (z := z - c) (hz.trans (div_le_div_of_nonneg_right one_le_two T.Λ_pos.le))).2
    rwa [add_sub_cancel] at h) hν, rfl, rfl, rfl⟩

/-- The width of the window of levels. -/
noncomputable def wd (n : ℕ) (J : ℝ) : ℝ := (n + 6 : ℕ) * Real.log J

/-- The set where the kernel part is a supersolution. -/
def PP (d : ℕ) (a b ρ : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | a < p.1 ∧ p.1 < b ∧ ‖p.2‖ < ρ}

/-- `J` is large. -/
structure JBig (d : ℕ) (g₀ g₁ Lg : ℝ) (n : ℕ) (J : ℝ) : Prop where
  J2 : 2 ≤ J
  g₁J : g₁ ≤ J
  g₀J : g₀⁻¹ ≤ J
  LJ : Lg ≤ J
  expJ : 4 * Real.exp (g₁ + 4) ≤ J
  timJ : (2 * wd n J + 1) / g₀ ≤ J
  volE : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ ENNReal.ofReal J
  volM : volume (Metric.ball (0 : Mink d) 1) ≤ ENNReal.ofReal J
  ρJ : 8 * (g₁ + 1) ≤ J

/-- The data of a ceiling at the scale `J`, level `Y`, with a kernel part `kp`. -/
structure JL (U : Uni d) (J Y t₀ ρ q ω : ℝ) (l : ℝ → ℝ) (kp : Jet d)
    (Mk : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (n r : ℕ) : Prop where
  big : JBig d U.g₀ U.g₁ U.Lg n J
  hη : U.η₁ ≤ t₀
  ht : U.v t₀ = Y - wd n J
  t₀J : |t₀| ≤ J
  ρ0 : 0 ≤ ρ
  ρr : ρ ≤ J ^ r
  r1 : 1 ≤ r
  hq : 1 ≤ q
  l0 : ∀ v, 0 ≤ l v
  lq : ∀ v, l v ≤ q
  hω : ω ≤ rw' d q
  hlip : U.Lg * (U.g₀⁻¹) ^ 2 ≤ ω
  rg : rx d q ≤ U.g₀
  hl : ∀ t, Y - wd n J - 1 < U.v t → U.v t < Y + wd n J + 1 → ((U.g t)⁻¹) ^ 2 = l (U.v t)
  gk : kp.Fine Mk (PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1)) q l ω (δq q)
  k_ge : ∀ p ∈ PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1), (J ^ n)⁻¹ ≤ kp.f p.1 p.2
  k_le : ∀ p ∈ PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1), kp.f p.1 p.2 ≤ J ^ n
  k_S : ∀ p ∈ PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1), (J ^ n)⁻¹ ≤ kp.S p.1 p.2

/-- The wall, at the distance `ρ`. -/
noncomputable def wal (d : ℕ) (q J Y ρ : ℝ) (n : ℕ) : Jet d :=
  wall d q ((2 * (n + 6) + 6 : ℕ) * Real.log J - rx d q * ρ) Y

lemma wal_f (q J Y ρ v : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : (wal d q J Y ρ n).f v x =
    Real.exp ((2 * (n + 6) + 6 : ℕ) * Real.log J - rx d q * ρ - rw' d q * (v - Y) + rx d q * √(1 + ‖x‖ ^ 2)) := rfl

lemma wal_pos (q J Y ρ v : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : 0 < (wal d q J Y ρ n).f v x := Real.exp_pos _

/-- The power of `J` in the bounds. -/
def kk (d n r : ℕ) : ℕ := 5 * n + 39 + (r + 2) * (d + 1)

namespace JL

variable {U : Uni d} {J Y t₀ ρ q ω : ℝ} {l : ℝ → ℝ} {kp : Jet d}
  {Mk : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {n r : ℕ} (h : JL U J Y t₀ ρ q ω l kp Mk n r)
include h

lemma J0 : 0 < J := by linarith [h.big.J2]
lemma J1 : 1 ≤ J := by linarith [h.big.J2]
lemma log0 : 0 ≤ Real.log J := Real.log_nonneg h.J1
lemma wd0 : 0 ≤ wd n J := mul_nonneg (Nat.cast_nonneg _) h.log0
lemma pow_eq (n : ℕ) : J ^ n = Real.exp (n * Real.log J) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log h.J0, Real.rpow_natCast]
lemma ple {m n : ℕ} (hmn : m ≤ n) : J ^ m ≤ J ^ n := pow_le_pow_right₀ h.J1 hmn
lemma g₁0 : 0 < U.g₁ := U.g₀_pos.trans_le ((U.g_ge 0).trans (U.g_le 0))

lemma expc {a : ℝ} (ha : a ≤ U.g₁ + 4) : 4 * Real.exp a ≤ J :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha) (by norm_num)).trans h.big.expJ

lemma r01 : 0 < rx d q ∧ rx d q ≤ 1 ∧ 0 < rw' d q ∧ rw' d q ≤ 1 := by
  have h1 := rx_pos d h.hq
  have h2 := rx_le d h.hq
  have h3 := rw'_le' d h.hq
  exact ⟨h1, by linarith, rw'_pos d h.hq, by linarith⟩

lemma good : (kp + wal d q J Y ρ n).Fine (fun v x => Mk v x + rw' d q * (wal d q J Y ρ n).f v x)
    (PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1)) q l ω (δq q) :=
  h.gk.add (prop_wall _ _ _ h.hq h.l0 h.lq h.hω).fine

/-- The wall is at most a power of `J` in the box. -/
lemma wall_up {v : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hv : Y - wd n J ≤ v)
    (hx : ‖x‖ ≤ ρ + (2 * wd n J + 1) / U.g₀) : (wal d q J Y ρ n).f v x ≤ J ^ (5 * n + 37) := by
  obtain ⟨r0, r1, w0, w1⟩ := h.r01
  have hg := U.g₀_pos
  have hL := h.log0
  have hw := h.wd0
  have hx0 := norm_nonneg x
  have h1 : √(1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖ := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h2 : rx d q * √(1 + ‖x‖ ^ 2) ≤ rx d q * (1 + (ρ + (2 * wd n J + 1) / U.g₀)) :=
    mul_le_mul_of_nonneg_left (h1.trans (by linarith)) r0.le
  have h3 : rx d q * ((2 * wd n J + 1) / U.g₀) ≤ 2 * wd n J + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hg, mul_comm]
    exact mul_le_mul_of_nonneg_left h.rg (by linarith)
  have h4 : rw' d q * (Y - v) ≤ wd n J := by
    have h6 := mul_le_mul_of_nonneg_left (show Y - v ≤ wd n J by linarith) w0.le
    have h7 := mul_le_mul_of_nonneg_right w1 hw
    linarith
  have h5 := h.expc (a := 2) (by linarith [h.g₁0])
  have h6 : Real.exp 2 ≤ J := by linarith [Real.exp_pos 2]
  calc (wal d q J Y ρ n).f v x ≤ Real.exp ((5 * n + 36 : ℕ) * Real.log J + 2) := by
        rw [wal_f]; refine Real.exp_le_exp.2 ?_
        rw [wd] at h2 h3 h4
        push_cast at h2 h3 h4 ⊢; linarith
    _ = J ^ (5 * n + 36) * Real.exp 2 := by rw [Real.exp_add, h.pow_eq (5 * n + 36)]
    _ ≤ J ^ (5 * n + 36) * J := by have := h.J0; gcongr
    _ = _ := (pow_succ _ _).symm

/-- The box of the ceiling. -/
noncomputable abbrev box (_ : JL U J Y t₀ ρ q ω l kp Mk n r) : Set (Mink d) :=
  bx U t₀ (Y + wd n J + 1 / 2) (ρ + (2 * wd n J + 1) / U.g₀)

lemma dur_ge {z : Mink d} (h1 : t₀ ≤ z.t) (h2 : U.v z.t ≤ Y + wd n J + 1) :
    z.t - t₀ ≤ (2 * wd n J + 1) / U.g₀ := by
  have h3 := U.v_sub_ge h1
  rw [h.ht] at h3
  rw [le_div_iff₀ U.g₀_pos]; linarith

lemma v_ge {t : ℝ} (ht : t₀ ≤ t) : Y - wd n J ≤ U.v t := by
  rw [← h.ht]; exact U.v_strictMono.monotone ht

/-- The open set of the configuration. -/
def Op (U : Uni d) (a b ρ : ℝ) : Set (Mink d) := {z | a < U.v z.t ∧ U.v z.t < b ∧ ‖z.x‖ < ρ}

omit h in
lemma isOpen_Op (a b ρ : ℝ) : IsOpen (Op U a b ρ) := by
  have ct : Continuous fun z : Mink d => U.v z.t := U.v_continuous.comp continuous_fst
  have cx : Continuous fun z : Mink d => z.x := continuous_snd
  exact (isOpen_lt continuous_const ct).inter ((isOpen_lt ct continuous_const).inter (isOpen_lt cx.norm continuous_const))

omit h in
lemma convex_Op (a b ρ : ℝ) : Convex ℝ (Op U a b ρ) := by
  have hlt : IsLinearMap ℝ fun z : Mink d => z.t := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hlx : IsLinearMap ℝ fun z : Mink d => z.x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hm : Monotone U.v := U.v_strictMono.monotone
  have e : Op U a b ρ = {z : Mink d | U.v z.t ∈ Ioo a b} ∩ (fun z : Mink d => z.x) ⁻¹' Metric.ball 0 ρ := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff, mem_setOf_eq, mem_Ioo, Op, and_assoc]
  rw [e]
  refine Convex.inter ?_ ((convex_ball _ _).is_linear_preimage hlx)
  have ho : ({s : ℝ | U.v s ∈ Ioo a b}).OrdConnected :=
    ⟨fun x hx y hy s hs => ⟨hx.1.trans_le (hm hs.1), (hm hs.2).trans_lt hy.2⟩⟩
  exact ho.convex.is_linear_preimage hlt

lemma box_Op {z : Mink d} (hz : z ∈ h.box) : z ∈ Op U (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1) := by
  have h1 := h.v_ge hz.1
  have h2 := hz.2.1
  have h3 := hz.2.2
  have h4 := h.big.timJ
  exact ⟨by linarith, by linarith, by linarith⟩

lemma f_ge {z : Mink d} (hz : z ∈ Op U (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1)) :
    (J ^ n)⁻¹ ≤ (kp + wal d q J Y ρ n).f (U.v z.t) z.x :=
  (h.k_ge (U.v z.t, z.x) hz).trans (le_add_of_nonneg_right (wal_pos _ _ _ _ _ _ _).le)

lemma f_up {z : Mink d} (hz : z ∈ h.box) : (kp + wal d q J Y ρ n).f (U.v z.t) z.x ≤ J ^ (5 * n + 38) := by
  have h1 := h.k_le (U.v z.t, z.x) (h.box_Op hz)
  have h2 := h.wall_up (h.v_ge hz.1) hz.2.2
  have h3 : J ^ n ≤ J ^ (5 * n + 37) := h.ple (by omega)
  have h4 : 0 < J ^ (5 * n + 37) := pow_pos h.J0 _
  change kp.f _ _ + (wal d q J Y ρ n).f _ _ ≤ _
  rw [pow_succ]
  nlinarith [h.big.J2]

lemma bdd_bx {z : Mink d} (hz : z ∈ h.box) : ‖z‖ ≤ J ^ (r + 2) := by
  have hJ := h.big.J2
  have hJ0 := h.J0
  have h1 := h.big.timJ
  refine max_le ?_ ?_
  · change |z.t| ≤ _
    have h2 := h.dur_ge hz.1 (by linarith [hz.2.1])
    have h3 : |z.t| ≤ |t₀| + |z.t - t₀| := by
      have := abs_add_le t₀ (z.t - t₀); rwa [add_sub_cancel] at this
    rw [abs_of_nonneg (sub_nonneg.2 hz.1)] at h3
    have h4 := h.t₀J
    have h5 : J ^ 2 ≤ J ^ (r + 2) := h.ple (by omega)
    nlinarith
  · change ‖z.x‖ ≤ _
    have h2 := hz.2.2
    have h3 := h.ρr
    have h4 : J ^ 1 ≤ J ^ r := h.ple h.r1
    have h5 : J ^ (r + 2) = J ^ 2 * J ^ r := by ring
    have h6 : 0 < J ^ r := by positivity
    have h7 : 2 ≤ J ^ 2 := by nlinarith
    rw [pow_one] at h4
    nlinarith

/-- The configuration. -/
noncomputable def cfg : JCfg d where
  U := U
  F := kp + wal d q J Y ρ n
  M := fun v x => Mk v x + rw' d q * (wal d q J Y ρ n).f v x
  P := PP d (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1)
  O := Op U (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1)
  v₁ := Y + wd n J + 1
  q := q
  ω := ω
  δ := δq q
  J := J
  y := Y
  l := l
  m₀ := (J ^ n)⁻¹
  k := kk d n r
  s := h.box
  openO := isOpen_Op _ _ _
  convO := convex_Op _ _ _
  OP := fun z hz => hz
  O_lt := fun z hz => hz.2.1
  m₀_pos := inv_pos.2 (pow_pos h.J0 _)
  f_low := fun z hz => h.f_ge hz
  conv := convex_bx _ _ _ _
  good := h.good
  hq := h.hq
  hδ := (δq_eq h.hq).le
  hδ1 := by
    have h1 := δq_eq h.hq
    have h2 : 1 ≤ q ^ 2 := one_le_pow₀ h.hq
    have h3 : 0 < δq q := by rw [δq]; have := h.hq; positivity
    nlinarith
  hℓ := fun z hz => h.hl _ hz.1 hz.2.1
  hlq := h.lq
  hlip := h.hlip
  J2 := h.big.J2
  g₁J := h.big.g₁J
  g₀J := h.big.g₀J
  LJ := h.big.LJ
  lt := fun z hz => h.box_Op hz
  after := fun z hz => h.hη.trans hz.1
  f_ge := fun z hz => (inv_anti₀ (pow_pos h.J0 _) (h.ple (by unfold kk; omega))).trans (h.f_ge (h.box_Op hz))
  f_le := fun z hz => (h.f_up hz).trans (h.ple (by unfold kk; omega))
  E_ge := fun z hz => by
    have h1 : (J ^ (n + 6))⁻¹ ≤ Real.exp (U.v z.t - Y) := by
      rw [h.pow_eq (n + 6), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by have := h.v_ge hz.1; rw [wd] at this; linarith)
    exact (inv_anti₀ (pow_pos h.J0 _) (h.ple (by unfold kk; omega))).trans h1
  E_le := fun z hz => by
    have h1 : Real.exp (U.v z.t - Y) ≤ J ^ (n + 6) * Real.exp 1 := by
      rw [h.pow_eq (n + 6), ← Real.exp_add]
      exact Real.exp_le_exp.2 (by have := hz.2.1; rw [wd] at this; linarith)
    have h2 := h.expc (a := 1) (by linarith [h.g₁0])
    have h3 := h.J0
    calc _ ≤ _ := h1
      _ ≤ J ^ (n + 6) * J := by gcongr; linarith [Real.exp_pos 1]
      _ = J ^ (n + 6 + 1) := (pow_succ _ _).symm
      _ ≤ _ := h.ple (by unfold kk; omega)
  S_ge := fun z hz => (inv_anti₀ (pow_pos h.J0 _) (h.ple (by unfold kk; omega))).trans
    ((h.k_S (U.v z.t, z.x) (h.box_Op hz)).trans (le_add_of_nonneg_right (α := ℝ)
      (mul_nonneg (sq_nonneg (rw' d q)) (wal_pos q J Y ρ (U.v z.t) n z.x).le)))

lemma cfg_W (z : Mink d) : h.cfg.W z = Real.exp (U.v z.t - Y) / (kp + wal d q J Y ρ n).f (U.v z.t) z.x := rfl

lemma reg_sub {z : Mink d} (hz : z ∈ reg d t₀ ρ) (hv : U.v z.t ≤ Y + wd n J + 1 / 2) : z ∈ h.box :=
  ⟨hz.1.le, hv, by have := h.dur_ge hz.1.le (by linarith); linarith [hz.2]⟩

lemma J6 {a : ℝ} (ha : a ≤ U.g₁ + 4) : Real.exp a * (J ^ 6)⁻¹ ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  have h1 := h.expc ha
  have e : (J ^ 4)⁻¹ / 4 = J ^ 2 / 4 * (J ^ 6)⁻¹ := by field_simp
  rw [e]; exact mul_le_mul_of_nonneg_right (by nlinarith [h.J1]) (by positivity)

/-- Under the threshold near the bottom of the region. -/
lemma W_bottom {z : Mink d} (hO : z ∈ Op U (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1))
    (hz : U.v z.t ≤ Y - wd n J + U.g₁) : h.cfg.W z ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  have hf := h.f_ge hO
  have hm : 0 < (J ^ n)⁻¹ := by positivity
  rw [cfg_W, div_le_iff₀ (hm.trans_le hf)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  have h1 : Real.exp (U.v z.t - Y) ≤ Real.exp U.g₁ * (J ^ (n + 6))⁻¹ := by
    rw [h.pow_eq (n + 6), ← Real.exp_neg, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by rw [wd] at hz; linarith)
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right (h.J6 (a := U.g₁) (by linarith)) hm.le
  refine le_trans (le_of_eq ?_) h2
  rw [mul_assoc, ← mul_inv, ← pow_add]; congr 3; ring

/-- Under the threshold near the side of the region. -/
lemma W_side {z : Mink d} (hO : z ∈ Op U (Y - wd n J - 1) (Y + wd n J + 1) (ρ + J + 1))
    (hz : U.v z.t ≤ Y + wd n J) (hx : ρ - 2 ≤ ‖z.x‖) :
    h.cfg.W z ≤ (J ^ 4)⁻¹ / 4 := by
  have hJ := h.J0
  obtain ⟨r0, r1, w0, w1⟩ := h.r01
  have hw0 := h.wd0
  have hk := (inv_pos.2 (pow_pos hJ n)).trans_le (h.k_ge (U.v z.t, z.x) hO)
  have hw : Real.exp (wd n J + 6 * Real.log J - 2) ≤ (kp + wal d q J Y ρ n).f (U.v z.t) z.x := by
    refine le_trans ?_ (le_add_of_nonneg_left hk.le)
    change _ ≤ (wal d q J Y ρ n).f (U.v z.t) z.x
    rw [wal_f]
    refine Real.exp_le_exp.2 ?_
    have h1 : ρ - 2 ≤ √(1 + ‖z.x‖ ^ 2) := hx.trans (Real.le_sqrt_of_sq_le (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 r0.le
    have h3 := mul_le_mul_of_nonneg_left (show U.v z.t - Y ≤ wd n J by linarith) w0.le
    have h4 := mul_le_mul_of_nonneg_right w1 hw0
    have e : ((2 * (n + 6) + 6 : ℕ) : ℝ) * Real.log J = 2 * wd n J + 6 * Real.log J := by rw [wd]; push_cast; ring
    rw [e]; linarith
  rw [cfg_W, div_le_iff₀ ((Real.exp_pos _).trans_le hw)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  have h5 := mul_le_mul_of_nonneg_right (h.J6 (a := 2) (by linarith [h.g₁0])) (Real.exp_pos (wd n J + 6 * Real.log J - 2)).le
  refine le_trans ?_ h5
  have e : (J ^ 6)⁻¹ = Real.exp (-(6 * Real.log J)) := by rw [h.pow_eq 6, ← Real.exp_neg]; norm_num
  rw [e, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

lemma margin {z : Mink d} (hz : z ∈ reg d t₀ ρ) (hv : U.v z.t ≤ Y + wd n J)
    (hW : (J ^ 4)⁻¹ / 2 < h.cfg.W z) {w : Mink d} (hw : ‖w - z‖ ≤ 1 / (2 * (U.g₁ + 1))) :
    w ∈ reg d t₀ ρ ∩ h.box := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hp : 0 < (J ^ 4)⁻¹ := by positivity
  have hO := h.box_Op (h.reg_sub hz (by linarith))
  have hle : 1 / (2 * (U.g₁ + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have ht : |w.t - z.t| ≤ 1 / (2 * (U.g₁ + 1)) :=
    (norm_fst_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw
  have hx : ‖w.x - z.x‖ ≤ 1 / 2 :=
    ((norm_snd_le (w - z : ℝ × EuclideanSpace ℝ (Fin d))).trans hw).trans hle
  have hvle : ∀ {a b : ℝ}, a ≤ b → U.v b - U.v a ≤ U.g₁ * (b - a) := fun {a b} hab =>
    image_sub_le_mul_sub_of_deriv_le (fun x => (U.deriv_v x).differentiableAt)
      (fun x => by rw [(U.deriv_v x).deriv]; exact U.g_le x) hab
  have h1 : t₀ + 1 < z.t := by
    by_contra h2
    push Not at h2
    have h3 := hvle hz.1.le
    have h4 : U.g₁ * (z.t - t₀) ≤ U.g₁ * 1 := mul_le_mul_of_nonneg_left (by linarith) hg1.le
    have := h.W_bottom hO (by rw [← h.ht]; linarith)
    linarith
  have h2 : ‖z.x‖ < ρ - 2 := by
    by_contra h3
    push Not at h3
    have := h.W_side hO hv h3
    linarith
  have ht' := abs_le.1 ht
  have hw1 : w ∈ reg d t₀ ρ := by
    refine ⟨by linarith, ?_⟩
    have h4 : ‖w.x‖ ≤ ‖z.x‖ + ‖w.x - z.x‖ := by
      have := norm_add_le z.x (w.x - z.x); rwa [add_sub_cancel] at this
    linarith
  refine ⟨hw1, h.reg_sub hw1 ?_⟩
  have hg : U.g₁ * (1 / (2 * (U.g₁ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  rcases le_total w.t z.t with h5 | h5
  · have := U.v_strictMono.monotone h5; linarith
  · have h6 := hvle h5
    have h7 := mul_le_mul_of_nonneg_left (show w.t - z.t ≤ 1 / (2 * (U.g₁ + 1)) by linarith) hg1.le
    linarith

/-- The region of the ceiling. -/
noncomputable def region : h.cfg.Reg where
  H := reg d t₀ ρ
  vb := Y + wd n J
  ρ := 1 / (2 * (U.g₁ + 1))
  γ := (J ^ 4)⁻¹
  R := J ^ (r + 2)
  openH := isOpen_reg _ _
  upperH := upper_reg _ _
  HO := fun z hz hv => by
    change U.v z.t < Y + wd n J + 1 at hv
    have h1 := h.v_ge hz.1.le
    have h2 := h.dur_ge hz.1.le hv.le
    have h3 := h.big.timJ
    exact ⟨by linarith, hv, by linarith [hz.2]⟩
  hs := fun z hz hv => h.reg_sub hz (hv.trans (by linarith))
  γ_pos := by have := h.J0; positivity
  ρ_pos := by have := h.g₁0; positivity
  vb_lt := by change Y + wd n J < Y + wd n J + 1; linarith
  margin := fun z hz hv hW w hw => h.margin hz hv hW hw
  R_nonneg := by have := h.J0; positivity
  bdd := fun z hz => h.bdd_bx hz
  R_le := by
    have hJ := h.big.J2
    have h1 : 1 ≤ J ^ (r + 2) := one_le_pow₀ (by linarith)
    calc J ^ (r + 2) + 1 ≤ J ^ (r + 2 + 1) := by rw [pow_succ J (r + 2)]; nlinarith
      _ ≤ _ := h.ple (by change r + 2 + 1 ≤ 5 * n + 39 + (r + 2) * (d + 1); nlinarith)
  sect := by
    have hJ := h.J0
    rw [Measure.addHaar_closedBall _ _ (by positivity), finrank_euclideanSpace, Fintype.card_fin]
    refine (mul_le_mul_right h.big.volE _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]
    exact h.ple (by change (r + 2) * d + 1 ≤ 5 * n + 39 + (r + 2) * (d + 1); nlinarith)
  vol := by
    have hJ := h.J0
    have h1 : h.box ⊆ Metric.closedBall (0 : Mink d) (J ^ (r + 2)) := fun z hz => by
      rw [mem_closedBall_zero_iff]; exact h.bdd_bx hz
    refine (measure_mono h1).trans ?_
    rw [Measure.addHaar_closedBall _ _ (by positivity), Mink.finrank_eq]
    refine (mul_le_mul_right h.big.volM _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← pow_mul, ← pow_succ]
    exact h.ple (by change (r + 2) * (d + 1) + 1 ≤ 5 * n + 39 + (r + 2) * (d + 1); omega)

/-- **The ceiling at the scale `J`, level `Y`**, for each measure `ν` that agrees with the volume of the
universe in the window. -/
theorem exists_ceil (ν : Measure (Mink d)) (hν : ν ≪ volume)
    (hW : ∀ A ⊆ {z : Mink d | t₀ ≤ z.t ∧ U.v z.t ≤ Y + wd n J + 1 / 2}, MeasurableSet A → ν A = U.μ A) :
    ∃ S : Ceil d (J ^ (12 * kk d n r + 40)) (Real.exp Y), S.μ = ν ∧
    S.D = {z | z ∈ reg d t₀ ρ ∧ U.v z.t ≤ Y + wd n J ∧
      Real.exp (U.v z.t - Y) / (kp + wal d q J Y ρ n).f (U.v z.t) z.x ≤ 1} ∧
    ∀ z ∈ S.D, S.U z = Real.exp (U.v z.t - Y) / (kp + wal d q J Y ρ n).f (U.v z.t) z.x - (J ^ 4)⁻¹ / 2 := by
  have hJ := h.J0
  have hg1 := h.g₁0
  have hρ : 4 / h.region.Λ ≤ h.region.ρ := by
    change 4 / J ^ (12 * kk d n r + 40) ≤ 1 / (2 * (U.g₁ + 1))
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have h1 : J ≤ J ^ (12 * kk d n r + 40) := le_self_pow₀ h.J1 (by omega)
    linarith [h.big.ρJ]
  obtain ⟨S, h1, h2, h3⟩ := exists_withMeasure h.region hρ ν
    (fun A hA hm => hW A (fun z hz => ⟨(hA hz).1, (hA hz).2.1⟩) hm) hν
  refine ⟨S, h1, h2, fun z hz => ?_⟩
  rw [h2] at hz
  rw [h3]; exact h.region.V_eq_of hz.1 hz.2.1

/-- The ceiling is bounded and Lipschitz, by powers of `J`. -/
lemma pb : Pb h.box J (4 * kk d n r + 5) fun z =>
    Real.exp (U.v z.t - Y) / (kp + wal d q J Y ρ n).f (U.v z.t) z.x := h.cfg.pb_W

end JL

end Sink

end UniverseBirth
