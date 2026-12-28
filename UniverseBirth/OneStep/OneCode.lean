/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Labeling.CompareCodes

/-!
# One code: the means
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace UniverseBirth

open Mink

variable {d m : ℕ}

/-- Bounds in a layer of thickness `ω` under `U - e`. -/
lemma exists_layer {U : Mink d → ℝ} (hU : Monotone U) (hUm : Measurable U) {e ω : ℝ}
    (he : 0 ≤ e) (hω : 0 < ω) (hω1 : ω ≤ 1) {m' : ℕ} (hm' : 8 ≤ m' * ω) :
    ∃ b' : Bounds (Mink d) m', Measurable b'.lo ∧ Measurable b'.hi ∧ ∀ z, e + ω < U z → U z ≤ 1 →
      (b'.lo z : ℝ) / m' ≤ U z - (e + ω / 2) - ω / 4 ∧
      U z - (e + ω / 2) + ω / 4 ≤ (b'.hi z : ℝ) / m' ∧
      U z - e - ω ≤ (b'.lo z : ℝ) / m' ∧ (b'.hi z : ℝ) / m' ≤ U z - e := by
  have hm0 : (0 : ℝ) < m' := by
    by_contra h
    have : (m' : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at hm'; linarith
  let u : Mink d → ℝ := fun z => min (U z) 1 - (e + ω / 2)
  have hu : Monotone u := fun z z' h => sub_le_sub_right (min_le_min_right 1 (hU h)) _
  have hum : Measurable u := (hUm.min measurable_const).sub_const _
  let x : Mink d → ℝ := fun z => m' * max (u z - ω / 4) 0
  let y : Mink d → ℝ := fun z => m' * max (u z + ω / 4) (ω / 2)
  have hx0 : ∀ z, 0 ≤ x z := fun z => mul_nonneg hm0.le (le_max_right _ _)
  have hxy : ∀ z, x z + 4 ≤ y z := fun z => by
    have h1 : max (u z - ω / 4) 0 + ω / 2 ≤ max (u z + ω / 4) (ω / 2) := by
      rcases le_total (u z - ω / 4) 0 with h | h
      · rw [max_eq_right h, zero_add]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hm0.le
    change (m' : ℝ) * _ + 4 ≤ m' * _
    nlinarith
  refine ⟨⟨fun z => ⌊x z⌋₊, fun z => ⌈y z⌉₊, fun z z' h => Nat.floor_mono ?_,
    fun z z' h => Nat.ceil_mono ?_, fun z => ?_, fun z => ?_⟩, ?_, ?_, fun z h1 h2 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (max_le_max_right _ (sub_le_sub_right (hu h) _)) hm0.le
  · exact mul_le_mul_of_nonneg_left (max_le_max_right _ (add_le_add_left (hu h) _)) hm0.le
  · have h3 : (⌊x z⌋₊ : ℝ) + 1 ≤ ⌈y z⌉₊ := by
      linarith [Nat.floor_le (hx0 z), hxy z, Nat.le_ceil (y z)]
    exact_mod_cast h3
  · refine Nat.ceil_le.2 ?_
    have h3 : max (u z + ω / 4) (ω / 2) ≤ 1 :=
      max_le (by have := min_le_right (U z) 1; change min _ _ - _ + _ ≤ _; linarith) (by linarith)
    calc y z ≤ m' * 1 := mul_le_mul_of_nonneg_left h3 hm0.le
      _ = _ := mul_one _
  · exact Nat.measurable_floor.comp (((hum.sub_const _).max measurable_const).const_mul _)
  · exact Nat.measurable_ceil.comp (((hum.add_const _).max measurable_const).const_mul _)
  · have hu1 : u z = U z - (e + ω / 2) := by change min _ _ - _ = _; rw [min_eq_left h2]
    have hx1 : x z = m' * (U z - (e + ω / 2) - ω / 4) := by
      change (m' : ℝ) * max _ _ = _; rw [hu1, max_eq_left (by linarith)]
    have hy1 : y z = m' * (U z - (e + ω / 2) + ω / 4) := by
      change (m' : ℝ) * max _ _ = _; rw [hu1, max_eq_left (by linarith)]
    have f1 := Nat.floor_le (hx0 z)
    have f2 := Nat.lt_floor_add_one (x z)
    have f3 := Nat.le_ceil (y z)
    have f4 := Nat.ceil_lt_add_one (show 0 ≤ y z by linarith [hx0 z, hxy z])
    change ((⌊x z⌋₊ : ℕ) : ℝ) / m' ≤ _ ∧ _ ≤ ((⌈y z⌉₊ : ℕ) : ℝ) / m' ∧ _ ≤ ((⌊x z⌋₊ : ℕ) : ℝ) / m' ∧
      ((⌈y z⌉₊ : ℕ) : ℝ) / m' ≤ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hm0]; linarith
    · rw [le_div_iff₀ hm0]; linarith
    · rw [le_div_iff₀ hm0]; nlinarith
    · rw [div_le_iff₀ hm0]; nlinarith

/-- The data of one step, at one scale. -/
structure Setup (d : ℕ) where
  /-- the ceiling -/
  U : Mink d → ℝ
  /-- the volume -/
  μ : Measure (Mink d)
  /-- the region where the ceiling matters -/
  A : Set (Mink d)
  /-- its neighbourhood -/
  N : Set (Mink d)
  /-- the end of the region -/
  𝒯 : Set (Mink d)
  /-- the region of the points that are labeled -/
  D : Set (Mink d)
  /-- density -/
  ϱ : Mink d → ℝ
  /-- slope of `U` -/
  σ : Mink d → ℝ
  /-- direction of the gradient of `U` -/
  p : Mink d → EuclideanSpace ℝ (Fin d)
  /-- template of the cubes -/
  χ : Mink d → ℝ
  /-- its derivative -/
  χ' : Mink d → Mink d →L[ℝ] ℝ
  (R κ η ϱ₀ ϱ₁ σ₀ σ₁ α δ B T ℓ r w₀ w₁ ρ P ε₂ L ω k γ S V ε₁ e₀ τ β ωβ : ℝ)
  /-- number of levels of a code -/
  m : ℕ
  /-- number of levels of a layer -/
  m' : ℕ
  /-- number of layers -/
  n : ℕ
  nice : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁
  monoU : Monotone U
  measU : Measurable U
  meas𝒯 : MeasurableSet 𝒯
  upper𝒯 : IsUpperSet 𝒯
  measA : MeasurableSet A
  volA : volume A ≤ ENNReal.ofReal V
  V_nonneg : 0 ≤ V
  measD : MeasurableSet D
  A_sub : A \ 𝒯 ⊆ D
  D_disj : Disjoint D 𝒯
  U_le : ∀ v ∉ 𝒯, U v ≤ 1
  hA : ∀ v ∉ 𝒯, ε₁ < U v → v ∈ A
  hμA : ∀ E ⊆ A, MeasurableSet E → μ E ≤ ENNReal.ofReal (2 * ϱ₁) * volume E
  hμ : μ ≪ volume
  template : Template α δ B χ χ'
  ε₁_nonneg : 0 ≤ ε₁
  ω_pos : 0 < ω
  ω_le : ω ≤ 1
  he₀ : ε₁ + ω ≤ e₀
  hm : 1 / (m : ℝ) ≤ ω / 2
  hm' : 8 ≤ m' * ω
  n_pos : 0 < n
  osc : ∀ c ∈ N, ∀ z : Mink d, ‖z‖ ≤ R → |U (c + z) - U c| ≤ ω / 4
  hR : (2 * d + 3) * α ≤ R
  T_pos : 0 < T
  ℓ_pos : 0 < ℓ
  hTℓ : 2 * T ≤ ℓ
  r_pos : 0 < r
  hrδ : r ≤ δ
  hrα : r ≤ α
  hr : ∀ c ∈ N, ∀ q, (1 - η) * ϱ c ≤ q → ∀ z : Mink d, z.t ∈ Icc 0 T →
      (∀ i, z.x i ∈ Icc (-(ℓ / 2)) (ℓ / 2)) → ‖frame q (p c) z‖ ≤ r
  hlif : ∀ c ∈ N, ‖lif T η ϱ p c‖ ≤ r
  hrρ : 2 * r ≤ ρ
  ρ_pos : 0 < ρ
  hρα : 2 * ρ ≤ α
  hP : ∀ c ∈ N, lf (p c) ≤ P
  w₀_pos : 0 < w₀
  hw₀ : ∀ c ∈ N, w₀ ≤ wid d T η ϱ σ c
  hw' : ∀ c ∈ N, wid d T η ϱ σ c ≤ ω / 2
  w₁_le : w₁ ≤ 1
  hw₁ : ∀ c ∈ N, σ c * (dil d ((1 + η) * ϱ c) * T) ≤ w₁
  hsep : 4 * κ + 2 * w₁ ≤ σ₀ * (ρ / (2 * P))
  κ_nonneg : 0 ≤ κ
  τ_nonneg : 0 ≤ τ
  hτ : 2 * τ ≤ w₀
  hinc : ∀ c ∈ N, ∀ v ∈ boxAt α c, |U (v + lif T η ϱ p c) - U v -
      σ c * (boost (-(p c)) (lif T η ϱ p c)).t| ≤ 2 * τ
  β_pos : 0 < β
  hβ : ∀ z ∈ A, ∀ u : Mink d, ‖u‖ ≤ (2 * d + 3) * β → z + u ∈ N ∧ |U (z + u) - U z| ≤ ωβ
  hkβ : k ≤ β
  ωβ_nonneg : 0 ≤ ωβ
  hκω : κ + w₁ ≤ ω / 4
  ε₂_nonneg : 0 ≤ ε₂
  hmass : (1 - ε₂) * α ^ (d + 1) ≤ ∫ v, χ v
  L_nonneg : 0 ≤ L
  k_nonneg : 0 ≤ k
  γ_nonneg : 0 ≤ γ
  hdiv : ∀ v ∈ A, ∫ c in N, (1 - η) * ϱ c / wid d T η ϱ σ c *
      (χ (v - c) - χ (v - lif T η ϱ p c - c)) ≤ -(γ * α ^ (d + 1))
  tel : ∀ f : Mink d → ℝ, Monotone f → Measurable f → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
    ∀ s, 0 ≤ s → ∫ v in A, (f (v + time s) - f v) ≤ s * S

lemma Nice.mono {U : Mink d → ℝ} {μ : Measure (Mink d)} {A A' N : Set (Mink d)} {ϱ σ : Mink d → ℝ}
    {p : Mink d → EuclideanSpace ℝ (Fin d)} {R κ η ϱ₀ ϱ₁ σ₀ σ₁ : ℝ}
    (h : Nice U μ A N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁) (hA : A' ⊆ A) :
    Nice U μ A' N ϱ σ p R κ η ϱ₀ ϱ₁ σ₀ σ₁ :=
  { h with thick := fun v hv => h.thick v (hA hv) }

/-- The properties of a code that are used. -/
structure Fine (s : Setup d) (b : Bounds (Mink d) s.m) : Prop where
  lo_meas : Measurable b.lo
  hi_meas : Measurable b.hi
  fine : ∀ z ∈ s.N, b.hi z ≤ b.lo (z + time s.k) + 1
  fine' : ∀ z ∈ s.N, z ∈ s.𝒯 → s.m ≤ b.lo (z + time s.k) + 1

namespace Setup

variable (s : Setup d)

/-- Volume of the band. -/
noncomputable def bandVol : ℝ := ((s.k + (2 * d + 3) * s.α) * s.S / s.ω + 4 * s.V) / s.n

/-- Volume of the points that are deleted. -/
noncomputable def lostVol : ℝ := s.V * ((d + 1) * (2 * s.ρ / s.α) + d * (2 * s.T / s.ℓ))

/-- Error in the means. -/
noncomputable def errMean : ℝ := 2 * s.ϱ₁ * s.bandVol +
  s.ϱ₁ / s.w₀ * (2 * s.τ * s.V + s.k * s.S + s.V / s.m) +
  s.ϱ₁ * s.V * (4 * s.η + (2 * s.η + s.ε₂) * s.L + 4 * (s.B + 1) * s.r ^ 2 / s.w₀)

/-- What is obtained for the means. -/
structure Means (b : Bounds (Mink d) s.m) {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω)
    (X : Ω → Set (Mink d)) (e : ℝ) (b' : Bounds (Mink d) s.m') (G K W : Set (Mink d)) : Prop where
  e_ge : s.e₀ ≤ e
  e_le : e ≤ s.e₀ + s.n * s.ω
  lo_meas : Measurable b'.lo
  hi_meas : Measurable b'.hi
  G_meas : MeasurableSet G
  K_meas : MeasurableSet K
  W_meas : MeasurableSet W
  K_sub : K ⊆ G
  G_sub : G ⊆ s.D
  W_sub : W ⊆ s.D ∩ s.A
  W_vol : volume W ≤ ENNReal.ofReal (s.bandVol + s.lostVol)
  good : ∀ y ∈ G, (b.hi y : ℝ) / s.m < s.U y - e - s.ω
  low : ∀ y ∈ K, s.U y - e - s.ω ≤ b'.lo y / s.m'
  high : ∀ y ∈ K, (b'.hi y : ℝ) / s.m' ≤ s.U y - e
  cover : ∀ v ∈ s.D, v ∈ W ∨ v ∈ K ∨ s.U v - e ≤ b.lo v / s.m
  mean : ∫ ω, b.logVol (X ω ∩ G) ∂Pr - ∫ ω, b'.logVol (X ω ∩ K) ∂Pr ≤
    -(s.γ * ∫ v, deficit b s.U s.𝒯 e v) + s.errMean

variable {s}

lemma V_ge (s : Setup d) : (volume s.A).toReal ≤ s.V :=
  ENNReal.toReal_le_of_le_ofReal s.V_nonneg s.volA

lemma S_nonneg (s : Setup d) : 0 ≤ s.S := by
  have h := s.tel (fun _ => 0) monotone_const measurable_const (fun _ => le_rfl)
    (fun _ => zero_le_one) 1 zero_le_one
  simpa using h

lemma tel_code (s : Setup d) (b : Bounds (Mink d) s.m) (hl : Measurable b.lo) {a : ℝ} (ha : 0 ≤ a) :
    ∫ v in s.A, ((b.lo (v + time a) : ℝ) / s.m - b.lo v / s.m) ≤ a * s.S := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ)) := measurable_from_top
  refine s.tel (fun v => (b.lo v : ℝ) / s.m) (fun x y h => ?_) ((hcast.comp hl).div_const _)
    (fun z => by positivity) (fun z => ?_) a ha
  · change (b.lo x : ℝ) / s.m ≤ b.lo y / s.m
    gcongr; exact b.lo_mono h
  · rw [div_le_one (by exact_mod_cast b.m_pos z)]
    exact_mod_cast (by have := b.lt z; have := b.le z; omega)

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
  {Ω' : Type*} [MeasurableSpace Ω'] {Pr' : Measure Ω'} [IsProbabilityMeasure Pr']

/-- **The means.** -/
theorem exists_means (s : Setup d) [NullSingletonClass s.μ] (b : Bounds (Mink d) s.m)
    (hb : Fine s b) {X : Ω → Set (Mink d)} (hX : IsPoissonProcess s.μ Pr X)
    {P' : Ω' → Set (Mink d)} (hP' : IsPoissonProcess volume Pr' P')
    (hLb : ∀ c ∈ s.N, -s.L ≤ Real.log (s.σ c * (dil d ((1 + s.η) * s.ϱ c) * s.T)) +
      (∫ ω, Real.log (Z (P' ω ∩ box s.T s.ℓ)) ∂Pr') / (s.T * s.ℓ ^ d)) :
    ∃ e b' G K W, s.Means b Pr X e b' G K W := by
  have hα := s.template.α_pos
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hω := s.ω_pos
  have hAf : volume s.A ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top s.volA
  have hS := s.S_nonneg
  have hV := s.V_ge
  have hϱ₁ := s.nice.ϱ₁_pos
  have hk0 := s.k_nonneg
  set a := s.k + (2 * d + 3) * s.α with hadef
  have ha : 0 ≤ a := by positivity
  obtain ⟨i, hi, hband⟩ := exists_level b hb.lo_meas s.measU s.measA hAf (e₀ := s.e₀) hω ha s.n_pos
    (s.tel_code b hb.lo_meas ha)
  set e := s.e₀ + i * s.ω with hedef
  have hn : (0 : ℝ) < s.n := by exact_mod_cast s.n_pos
  have hBd : (volume (band b s.U s.A e s.ω a)).toReal ≤ s.bandVol := by
    refine hband.trans ?_
    rw [bandVol]; gcongr
  have he0 : s.e₀ ≤ e := by rw [hedef]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hω.le]
  have he1 : e ≤ s.e₀ + s.n * s.ω := by
    have : (i : ℝ) ≤ s.n := by exact_mod_cast hi.le
    rw [hedef]; gcongr
  have hε := s.he₀
  have hε0 := s.ε₁_nonneg
  have hepos : 0 ≤ e := by linarith
  obtain ⟨g, J, hJ, hsum⟩ := s.nice.sum_le b s.template s.measU s.meas𝒯 s.upper𝒯 hb.lo_meas hb.hi_meas
    s.U_le s.hA s.measA hk0 hb.fine hb.fine' hε0 hω (hε.trans he0) s.hm s.osc s.hR s.T_pos s.hrδ s.hrα
    s.hlif s.w₀_pos s.hw₀ s.hw' s.hinc s.hτ s.τ_nonneg s.hdiv (s.tel_code b hb.lo_meas hk0)
  let G := goodSet s.α g J
  have hG1 : ∀ y ∈ G, y ∉ s.𝒯 ∧ (b.hi y : ℝ) / s.m < s.U y - e - s.ω := fun y hy => by
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact (hJ j).1 hj y hy
  have hG2 : ∀ y ∈ G, e + s.ω < s.U y := fun y hy => by
    have := (hG1 y hy).2
    have h0 : (0 : ℝ) ≤ b.hi y / s.m := by positivity
    linarith
  have hGA : G ⊆ s.A := fun y hy => s.hA y (hG1 y hy).1 (by linarith [hG2 y hy])
  have hGm : MeasurableSet G := J.measurableSet_biUnion fun j _ => measurableSet_boxAt _ _
  have hJN : ∀ j ∈ J, tile s.α s.α j + g ∈ s.N := fun j hj => by
    have h0 : (time (s.α / 2) : Mink d) ∈ box s.α s.α := by
      refine ⟨⟨by change 0 < s.α / 2; linarith, by change s.α / 2 < s.α; linarith⟩, fun i => ?_⟩
      have : (time (s.α / 2) : Mink d).x i = 0 := rfl
      rw [this]; constructor <;> linarith
    have h1 : tile s.α s.α j + g + time (s.α / 2) ∈ boxAt s.α (tile s.α s.α j + g) := by
      change _ - _ ∈ box _ _; rwa [add_sub_cancel_left]
    refine s.nice.thick _ (hGA (mem_iUnion₂.2 ⟨j, hj, h1⟩)) _ ?_
    rw [add_sub_cancel_left]
    exact (norm_le_of_mem_box h0).trans ((mul_le_mul_of_nonneg_right (by linarith) hα.le).trans s.hR)
  obtain ⟨b', hl', hh', hb'⟩ := exists_layer s.monoU s.measU hepos hω s.ω_le s.hm'
  have hb'G := fun y (hy : y ∈ G) => hb' y (hG2 y hy) (s.U_le y (hG1 y hy).1)
  have hGf : volume G ≠ ∞ := ne_top_of_le_ne_top hAf (measure_mono hGA)
  have hnice := s.nice.mono hGA
  have hR' : (d + 2) * s.α ≤ s.R := le_trans (mul_le_mul_of_nonneg_right (by linarith) hα.le) s.hR
  have hρ1 : s.ρ ≤ s.α := by linarith [s.hρα, s.ρ_pos]
  have hmean := hnice.mean_gap (Pr := Pr) (Pr' := Pr') s.monoU b hb.lo_meas hb.hi_meas (e + s.ω / 2) s.ω
    s.template hR' s.ρ_pos hρ1 s.hP s.T_pos s.ℓ_pos s.w₁_le s.hw₁ s.hsep s.r_pos s.hrδ s.w₀_pos s.hw₀
    g J hJN (fun j hj z hz => mem_iUnion₂.2 ⟨j, hj, hz⟩) hGm hGf b' hl' hh' (fun z hz => (hb'G z hz).1)
    (fun z hz => (hb'G z hz).2.1) s.hκω hX hP' s.hr s.hrρ s.ε₂_nonneg s.hmass s.L_nonneg hLb
  set 𝒻 := goodFamily (ℓ := s.ℓ) hnice s.monoU (e + s.ω / 2) hα hR' s.ρ_pos hρ1 s.hP s.T_pos s.w₁_le
    s.hw₁ s.hsep g J hJN with h𝒻
  have hQ : ∀ j, 𝒻.Q j = coreAt s.α s.ρ (tile s.α s.α (j : Idx d) + g) := fun _ => rfl
  have hq : ∀ j, 𝒻.ϱ j = (1 + s.η) * s.ϱ (tile s.α s.α (j : Idx d) + g) := fun _ => rfl
  have hp : ∀ j, 𝒻.p j = s.p (tile s.α s.α (j : Idx d) + g) := fun _ => rfl
  clear_value 𝒻
  have hKG : 𝒻.kept ⊆ G := by
    intro z hz
    obtain ⟨j, hj, -⟩ := mem_iUnion.1 hz
    rw [hQ] at hj
    exact mem_iUnion₂.2 ⟨j, j.2, coreAt_subset s.ρ_pos.le _ hj⟩
  have hKm := 𝒻.measurableSet_kept
  have hlost : volume (G \ 𝒻.kept) ≤ ENNReal.ofReal s.lostVol := by
    have h1 := 𝒻.volume_sdiff_kept s.T_pos s.ℓ_pos s.hTℓ hα s.ρ_pos.le s.hρα _ hQ (r := s.r)
      (fun j z hz => by
        rw [hq, hp]
        have hc := hJN j j.2
        refine s.hr _ hc _ ?_ z ⟨hz.1.1.le, hz.1.2.le⟩ fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩
        have := s.nice.ϱ₀_pos.trans_le (s.nice.ϱ_ge _ hc)
        have := s.nice.η_nonneg
        nlinarith) s.hrρ
    have h2 : G = ⋃ j : J, boxAt s.α (tile s.α s.α (j : Idx d) + g) := by
      ext z; simp [G, goodSet]
    rw [h2]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := sum_volume_le hα g J hGm hGf
    have h4 : ∑ j ∈ J, (volume (boxAt s.α (tile s.α s.α j + g) ∩ G)).toReal = J.card * s.α ^ (d + 1) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun j hj => ?_
      have h6 : boxAt s.α (tile s.α s.α j + g) ⊆ G := fun z hz => mem_iUnion₂.2 ⟨j, hj, hz⟩
      rw [inter_eq_left.2 h6, volume_boxAt hα,
        ENNReal.toReal_ofReal (by positivity)]
    rw [h4] at h3
    have h5 := h3.trans ((ENNReal.toReal_mono hAf (measure_mono hGA)).trans hV)
    rw [Fintype.card_coe, lostVol]
    have := s.ρ_pos; have := s.T_pos; have := s.ℓ_pos
    gcongr
  let Nu : Set (Mink d) := (⋃ k : Idx d, boxAt s.α (tile s.α s.α k + g))ᶜ
  have hNm : MeasurableSet Nu := (MeasurableSet.iUnion fun k => measurableSet_boxAt _ _).compl
  have hN0 : volume Nu = 0 := by
    have h1 : Nu = (fun z => z - g) ⁻¹'
        (⋃ k : Idx d, shiftBy (tile s.α s.α k) '' (box s.α s.α : Set (Mink d)))ᶜ := by
      ext z
      simp only [Nu, mem_compl_iff, mem_iUnion, mem_preimage, mem_image, not_iff_not]
      refine exists_congr fun k => ⟨fun h => ⟨_, h, ?_⟩, ?_⟩
      · rw [shiftBy_apply]; abel
      · rintro ⟨y, hy, h⟩
        rw [shiftBy_apply] at h
        change z - _ ∈ box _ _
        have : z - (tile s.α s.α k + g) = y := by
          rw [← sub_add_cancel z g, ← h]; abel
        rwa [this]
    rw [h1]
    refine (measurePreserving_sub_right volume g).measure_preimage ?_ |>.trans (ae_mem_tiles hα hα)
    exact NullMeasurableSet.of_null (ae_mem_tiles hα hα)
  let W : Set (Mink d) := s.D ∩ s.A ∩ (band b s.U s.A e s.ω a ∪ G \ 𝒻.kept ∪ Nu)
  have hBm := measurableSet_band (e := e) (ω := s.ω) (a := a) b s.measU s.measA hb.lo_meas
  refine ⟨e, b', G, 𝒻.kept, W, he0, he1, hl', hh', hGm, hKm,
    (s.measD.inter s.measA).inter ((hBm.union (MeasurableSet.diff hGm hKm)).union hNm), hKG,
    fun y hy => s.A_sub ⟨hGA hy, (hG1 y hy).1⟩, inter_subset_left, ?_, fun y hy => (hG1 y hy).2,
    fun y hy => (hb'G y (hKG hy)).2.2.1, fun y hy => (hb'G y (hKG hy)).2.2.2, fun v hv => ?_, ?_⟩
  · refine (measure_mono inter_subset_right).trans ((measure_union_le _ _).trans ?_)
    rw [hN0, add_zero, ENNReal.ofReal_add ?_ ?_]
    · refine (measure_union_le _ _).trans (add_le_add ?_ hlost)
      rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top hAf (measure_mono (fun z hz => hz.1 :
        band b s.U s.A e s.ω a ⊆ s.A)))]
      exact ENNReal.ofReal_le_ofReal hBd
    · exact ENNReal.toReal_nonneg.trans hBd
    · have := s.ρ_pos; have := s.T_pos; have := s.ℓ_pos; have := s.V_nonneg
      rw [lostVol]; positivity
  · by_cases h1 : s.U v - e ≤ b.lo v / s.m
    · exact Or.inr (Or.inr h1)
    rw [not_le] at h1
    have hvT : v ∉ s.𝒯 := disjoint_left.1 s.D_disj hv
    have h0 : (0 : ℝ) ≤ b.lo v / s.m := by positivity
    have hvA : v ∈ s.A := s.hA v hvT (by linarith)
    by_cases h2 : v ∈ 𝒻.kept
    · exact Or.inr (Or.inl h2)
    refine Or.inl ⟨⟨hv, hvA⟩, ?_⟩
    by_cases h3 : v ∈ Nu
    · exact Or.inr h3
    left
    obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 h3)
    by_cases h4 : j ∈ J
    · exact Or.inr ⟨mem_iUnion₂.2 ⟨j, h4, hj⟩, h2⟩
    left
    have hc : tile s.α s.α j + g ∈ s.N := by
      refine s.nice.thick v hvA _ ((norm_le_of_mem_box hj).trans
        ((mul_le_mul_of_nonneg_right (by linarith) hα.le).trans s.hR))
    exact s.nice.mem_band b hα hepos s.U_le hb.fine hb.fine' s.hm s.osc hc s.hR
      (fun h => h4 ((hJ j).2 h)) hj hvT hvA (by linarith)
  · rw [errMean]
    have h1 : 2 * s.ϱ₁ * (volume (band b s.U s.A e s.ω a)).toReal ≤ 2 * s.ϱ₁ * s.bandVol := by
      gcongr
    have hw := s.w₀_pos
    have hκ := s.τ_nonneg
    have h2 : s.ϱ₁ / s.w₀ * (2 * s.τ * (volume s.A).toReal + s.k * s.S + (volume s.A).toReal / s.m) ≤
        s.ϱ₁ / s.w₀ * (2 * s.τ * s.V + s.k * s.S + s.V / s.m) := by gcongr
    have h3 : s.ϱ₁ * (volume G).toReal * (4 * s.η + (2 * s.η + s.ε₂) * s.L + 4 * (s.B + 1) * s.r ^ 2 / s.w₀) ≤
        s.ϱ₁ * s.V * (4 * s.η + (2 * s.η + s.ε₂) * s.L + 4 * (s.B + 1) * s.r ^ 2 / s.w₀) := by
      have := s.nice.η_nonneg; have := s.ε₂_nonneg; have := s.L_nonneg; have := s.template.B_nonneg
      have := (ENNReal.toReal_mono hAf (measure_mono hGA)).trans hV
      gcongr
    linarith

end Setup

end UniverseBirth
