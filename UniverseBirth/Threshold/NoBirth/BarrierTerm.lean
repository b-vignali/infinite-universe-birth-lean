/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.SmallDerivatives

/-!
# One term of the sinking barrier

`b e^{ε(w)} (c(w) + m(θ(w), λ x - z))` with `w = v - s`, where `m` solves the heat equation. If the scalar
functions satisfy a list of numerical inequalities, all the conditions `Sink.Prop'` hold.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace UniverseBirth

namespace Sink

variable {d : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A solution of the heat equation with its derivatives. -/
structure Heat (d : ℕ) where
  m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  G : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  Gh : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  h : ℝ → EuclideanSpace ℝ (Fin d) → ℝ
  hh : ℝ → EuclideanSpace ℝ (Fin d) → ℝ

/-- The derivatives are right at `(t, x)`. -/
structure Heat.At (H : Heat d) (t : ℝ) (x : 𝔼) : Prop where
  dm : HasFDerivAt (fun q : ℝ × 𝔼 => H.m q.1 q.2) (dv (H.h t x) (H.G t x)) (t, x)
  dG : HasFDerivAt (fun q : ℝ × 𝔼 => H.G q.1 q.2) (dV (H.Gh t x) (H.L t x)) (t, x)
  dh : HasFDerivAt (fun q : ℝ × 𝔼 => H.h q.1 q.2) (dv (H.hh t x) (H.Gh t x)) (t, x)
  tr : tr (H.L t x) = H.h t x

/-- The scalar functions of one term. -/
structure Sc where
  (θ μ μ' ε ε₁ ε₂ c c₁ c₂ a : ℝ → ℝ)

/-- One term of the barrier. -/
noncomputable def ctr (H : Heat d) (C : Sc) (b lam s : ℝ) (z : 𝔼) : Jet d where
  f v x := b * Real.exp (C.ε (v - s)) * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z))
  fv v x := b * Real.exp (C.ε (v - s)) * (C.ε₁ (v - s) * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)) +
    (C.c₁ (v - s) - C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z)))
  fvv v x := b * Real.exp (C.ε (v - s)) * ((C.ε₂ (v - s) + C.ε₁ (v - s) ^ 2) *
      (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)) +
    2 * C.ε₁ (v - s) * (C.c₁ (v - s) - C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z)) +
    (C.c₂ (v - s) - C.μ' (v - s) * H.h (C.θ (v - s)) (lam • x - z) +
      C.μ (v - s) ^ 2 * H.hh (C.θ (v - s)) (lam • x - z)))
  G v x := (b * Real.exp (C.ε (v - s)) * lam) • H.G (C.θ (v - s)) (lam • x - z)
  Gv v x := (b * Real.exp (C.ε (v - s)) * lam) • (C.ε₁ (v - s) • H.G (C.θ (v - s)) (lam • x - z) -
    C.μ (v - s) • H.Gh (C.θ (v - s)) (lam • x - z))
  L v x := (b * Real.exp (C.ε (v - s)) * lam ^ 2) • H.L (C.θ (v - s)) (lam • x - z)
  S v x := C.a v ^ 2 * (b * Real.exp (C.ε (v - s)) * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)))

section Comp

lemma has_inner {θ : ℝ → ℝ} {μ v s lam : ℝ} {x z : 𝔼} (hθ : HasDerivAt θ (-μ) (v - s)) :
    HasFDerivAt (fun q : ℝ × 𝔼 => ((θ (q.1 - s), lam • q.2 - z) : ℝ × 𝔼))
      ((((ContinuousLinearMap.fst ℝ ℝ 𝔼).smulRight (-μ))).prod (lam • ContinuousLinearMap.snd ℝ ℝ 𝔼)) (v, x) := by
  have h1 : HasDerivAt (fun v => θ (v - s)) (-μ) v := by
    have := hθ.comp v ((hasDerivAt_id v).sub_const s)
    rwa [mul_one] at this
  have h2 := h1.hasFDerivAt.comp (v, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x)))
  have h3 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (v, x))).const_smul lam).sub_const z
  refine (h2.prodMk h3).congr_fderiv ?_
  ext w <;> simp

lemma comp_dv {θ : ℝ → ℝ} {μ v s lam : ℝ} {x z : 𝔼} {F : ℝ × 𝔼 → ℝ} {α : ℝ} {g : 𝔼} (hθ : HasDerivAt θ (-μ) (v - s))
    (hF : HasFDerivAt F (dv α g) (θ (v - s), lam • x - z)) :
    HasFDerivAt (fun q : ℝ × 𝔼 => F (θ (q.1 - s), lam • q.2 - z)) (dv (-(μ * α)) (lam • g)) (v, x) := by
  refine (HasFDerivAt.comp (v, x) (f := fun q : ℝ × 𝔼 => ((θ (q.1 - s), lam • q.2 - z) : ℝ × 𝔼)) hF
    (has_inner hθ)).congr_fderiv ?_
  ext w
  · simp; ring
  · simp [real_inner_smul_left, real_inner_smul_right]

lemma comp_dV {θ : ℝ → ℝ} {μ v s lam : ℝ} {x z : 𝔼} {F : ℝ × 𝔼 → 𝔼} {α : 𝔼} {g : 𝔼 →L[ℝ] 𝔼} (hθ : HasDerivAt θ (-μ) (v - s))
    (hF : HasFDerivAt F (dV α g) (θ (v - s), lam • x - z)) :
    HasFDerivAt (fun q : ℝ × 𝔼 => F (θ (q.1 - s), lam • q.2 - z)) (dV (-(μ • α)) (lam • g)) (v, x) := by
  refine (HasFDerivAt.comp (v, x) (f := fun q : ℝ × 𝔼 => ((θ (q.1 - s), lam • q.2 - z) : ℝ × 𝔼)) hF
    (has_inner hθ)).congr_fderiv ?_
  ext w j <;> simp

/-- A function of `v` times a vector. -/
lemma smul_dV {v : ℝ} {x : 𝔼} {e : ℝ → ℝ} {e' : ℝ} {F : ℝ × 𝔼 → 𝔼} {α : 𝔼} {g : 𝔼 →L[ℝ] 𝔼} (he : HasDerivAt e e' v)
    (hF : HasFDerivAt F (dV α g) (v, x)) :
    HasFDerivAt (fun q : ℝ × 𝔼 => e q.1 • F q) (dV (e' • F (v, x) + e v • α) (e v • g)) (v, x) := by
  have h1 := he.hasFDerivAt.comp (v, x) (hasFDerivAt_fst (𝕜 := ℝ) (p := (v, x)))
  refine (HasFDerivAt.smul h1 hF).congr_fderiv ?_
  ext w j
  · simp; ring
  · simp

lemma dv_add' {f g : ℝ × 𝔼 → ℝ} {α β : ℝ} {G H : 𝔼} {q : ℝ × 𝔼} (hf : HasFDerivAt f (dv α G) q)
    (hg : HasFDerivAt g (dv β H) q) : HasFDerivAt (fun q => f q + g q) (dv (α + β) (G + H)) q := by
  refine (hf.add hg).congr_fderiv ?_
  ext w <;> simp [inner_add_left]

lemma dv_smul' {f : ℝ × 𝔼 → ℝ} {α : ℝ} {G : 𝔼} {q : ℝ × 𝔼} (r : ℝ) (hf : HasFDerivAt f (dv α G) q) :
    HasFDerivAt (fun q => r * f q) (dv (r * α) (r • G)) q := by
  refine (hf.const_smul r).congr_fderiv ?_
  ext w <;> simp [real_inner_smul_left]

lemma dv_cast {f : ℝ × 𝔼 → ℝ} {α β : ℝ} {G H : 𝔼} {q : ℝ × 𝔼} (hf : HasFDerivAt f (dv α G) q) (h : α = β)
    (h' : G = H) : HasFDerivAt f (dv β H) q := by rw [← h, ← h']; exact hf

end Comp

/-- The numerical conditions at the level `w`; `ℓ2` is the diffusion there, and `u` is the value of
`c + m`. -/
structure Num (H : Heat d) (C : Sc) (lam q ω ℓ2 w a : ℝ) (y : 𝔼) : Prop where
  dθ : HasDerivAt C.θ (-C.μ w) w
  dμ : HasDerivAt C.μ (C.μ' w) w
  dε : HasDerivAt C.ε (C.ε₁ w) w
  dε₁ : HasDerivAt C.ε₁ (C.ε₂ w) w
  dc : HasDerivAt C.c (C.c₁ w) w
  dc₁ : HasDerivAt C.c₁ (C.c₂ w) w
  at' : H.At (C.θ w) y
  a0 : 0 ≤ a
  aω : ω ≤ a
  aδ : a ^ 2 ≤ δq q
  μ0 : 0 ≤ C.μ w
  c0 : 0 ≤ C.c w
  m0 : 0 ≤ H.m (C.θ w) y
  bd : ∃ r₁ r₂ r₃ r₄ r₅ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₄ ∧
    ‖H.G (C.θ w) y‖ ≤ r₁ * (C.c w + H.m (C.θ w) y) ∧
    ‖H.L (C.θ w) y‖ ≤ r₂ * (C.c w + H.m (C.θ w) y) ∧
    |H.h (C.θ w) y| ≤ r₃ * (C.c w + H.m (C.θ w) y) ∧
    ‖H.Gh (C.θ w) y‖ ≤ r₄ * (C.c w + H.m (C.θ w) y) ∧
    |H.hh (C.θ w) y| ≤ r₅ * (C.c w + H.m (C.θ w) y) ∧
    lam ^ 2 * r₁ ^ 2 ≤ a ∧ lam ^ 2 * r₂ ≤ a ∧ C.μ w * r₃ ≤ a / 8 ∧
    |C.μ' w| * r₃ ≤ a ^ 2 / 16 ∧ C.μ w ^ 2 * r₅ ≤ a ^ 2 / 16 ∧
    4 * (lam ^ 2 * (C.μ w ^ 2 * r₄ ^ 2)) ≤ a ^ 3 ∧
    |ℓ2 - C.μ w| * r₃ + C.ε₁ w ≤ -(100 * q ^ 2 * (1 + d) * a ^ 2)
  e1 : |C.ε₁ w| ≤ a / 2
  e2 : |C.ε₂ w| ≤ a ^ 2 / 4
  c1 : C.c₁ w ≤ 0
  c1' : |C.c₁ w| ≤ a / 8 * C.c w
  c2 : |C.c₂ w| ≤ a ^ 2 / 16 * C.c w

/-- **One term is a supersolution, with all its relative derivatives small.** -/
lemma prop_ctr {H : Heat d} {C : Sc} {b lam s q ω : ℝ} {z : 𝔼} {l : ℝ → ℝ} {P : Set (ℝ × 𝔼)} (hb : 0 ≤ b)
    (hN : ∀ v x, (v, x) ∈ P → Num H C lam q ω (l v * lam ^ 2) (v - s) (C.a v) (lam • x - z)) :
    Prop' (ctr H C b lam s z) C.a P q l ω (δq q) := by
  have d1 : ∀ {g : ℝ → ℝ} {g' v : ℝ}, HasDerivAt g g' (v - s) → HasDerivAt (fun v => g (v - s)) g' v :=
    fun {g g' v} hg => by
      have := hg.comp v ((hasDerivAt_id v).sub_const s)
      rwa [mul_one] at this
  have dB : ∀ v x, (v, x) ∈ P → HasDerivAt (fun v => b * Real.exp (C.ε (v - s)))
      (C.ε₁ (v - s) * (b * Real.exp (C.ε (v - s)))) v := fun v x hv => by
    refine ((d1 (hN v x hv).dε).exp.const_mul b).congr_deriv ?_; ring
  have key : ∀ v x, (v, x) ∈ P → 0 ≤ b * Real.exp (C.ε (v - s)) ∧
      0 ≤ C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) := fun v x hv =>
    ⟨mul_nonneg hb (Real.exp_pos _).le, add_nonneg (hN v x hv).c0 (hN v x hv).m0⟩
  have mulB : ∀ {B u : ℝ}, 0 ≤ B → 0 ≤ u → ∀ {r t : ℝ}, r * u ≤ t * u → B * (r * u) ≤ t * (B * u) :=
    fun {B u} hB hu {r t} h => by
      have := mul_le_mul_of_nonneg_left h hB; linarith
  refine ⟨fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => rfl,
    fun v x hv => (hN v x hv).a0, fun v x hv => (hN v x hv).aω, fun v x hv => (hN v x hv).aδ, fun v x hv => ?_,
    fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_, fun v x hv => ?_⟩
  · have h := hN v x hv
    have h1 := dv_add' (Stat.dv_of_v x (d1 h.dc)) (comp_dv (lam := lam) (x := x) (z := z) h.dθ h.at'.dm)
    refine dv_cast (Jet.dv_mul (Stat.dv_of_v x (dB v x hv)) h1) ?_ ?_
    · change _ = b * _ * (_ * _ + (_ - _)); ring
    · change _ = (b * _ * lam) • _
      rw [smul_zero, zero_add, zero_add, smul_smul]
  · have h := hN v x hv
    have h1 := dv_add' (Stat.dv_of_v x (d1 h.dc)) (comp_dv (lam := lam) (x := x) (z := z) h.dθ h.at'.dm)
    have h2 := Jet.dv_mul (Stat.dv_of_v x (d1 h.dε₁)) h1
    have h3 := Jet.dv_mul (Stat.dv_of_v x (d1 h.dμ)) (comp_dv (lam := lam) (x := x) (z := z) h.dθ h.at'.dh)
    have h4 := dv_add' h2 (dv_add' (Stat.dv_of_v x (d1 h.dc₁)) (dv_smul' (-1) h3))
    have h5 := Jet.dv_mul (Stat.dv_of_v x (dB v x hv)) h4
    refine (dv_cast h5 (β := (ctr H C b lam s z).fvv v x) (H := (ctr H C b lam s z).Gv v x) ?_ ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => ?_)
    · simp only [ctr]; ring
    · simp only [ctr, smul_zero, zero_add, smul_add, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
      congr 2 <;> ring
    · simp only [ctr]; ring
  · have h := hN v x hv
    have h1 := comp_dV (lam := lam) (x := x) (z := z) h.dθ h.at'.dG
    have h2 := smul_dV ((dB v x hv).mul_const lam) h1
    refine h2.congr_fderiv ?_
    simp only [ctr]
    congr 1
    · rw [smul_neg, ← sub_eq_add_neg, smul_sub, smul_smul, smul_smul]
      congr 2; ring
    · rw [smul_smul]; congr 1; ring
  · exact mul_nonneg (key v x hv).1 (key v x hv).2
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    have ha0 := h.a0; have hμ0 := h.μ0; have hc1 := h.c1
    simp only [ctr, tr_smul, h.at'.tr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b3 ⊢
    generalize H.h (C.θ (v - s)) (lam • x - z) = hh at b3 ⊢
    have h1 : (l v * lam ^ 2 - C.μ (v - s)) * hh ≤ |l v * lam ^ 2 - C.μ (v - s)| * r₃ * u := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left b3 (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right n7 hu
    have h3 := mul_le_mul_of_nonneg_left (show C.ε₁ (v - s) * u + (C.c₁ (v - s) - C.μ (v - s) * hh) +
      l v * lam ^ 2 * hh ≤ -(100 * q ^ 2 * (1 + d) * C.a v ^ 2) * u by linarith) hB
    linarith
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    have ha0 := h.a0; have hμ0 := h.μ0; have hm0 := h.m0
    have k1 := h.e1; have k2 := h.c1'
    simp only [ctr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    rw [abs_mul, abs_of_nonneg hB]
    have h1 : C.a v / 8 * C.c (v - s) ≤ C.a v / 8 * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b3 h1 ⊢
    have h2 : |C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z)| ≤ C.a v / 8 * u := by
      rw [abs_mul, abs_of_nonneg hμ0]
      have := mul_le_mul_of_nonneg_left b3 hμ0
      have := mul_le_mul_of_nonneg_right n3 hu; linarith
    have h3 : |C.ε₁ (v - s) * u| ≤ C.a v / 2 * u := by
      rw [abs_mul, abs_of_nonneg hu]; exact mul_le_mul_of_nonneg_right k1 hu
    have h4 := (abs_add_le (C.ε₁ (v - s) * u) (C.c₁ (v - s) - C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z))).trans
      (add_le_add_right (abs_sub _ _) _)
    have h5 : 0 ≤ C.a v * u := mul_nonneg ha0 hu
    have h6 := mul_le_mul_of_nonneg_left (h4.trans (show _ ≤ C.a v * u by linarith)) hB
    linarith
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    simp only [ctr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b1 ⊢
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) b1 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (B * lam))
    have h3 := mul_le_mul_of_nonneg_right n1 (sq_nonneg (B * u))
    linarith
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    have ha0 := h.a0; have hμ0 := h.μ0; have hm0 := h.m0
    have k1 := h.e1; have k2 := h.c1'; have k3 := h.e2; have k4 := h.c2
    simp only [ctr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    rw [abs_mul, abs_of_nonneg hB]
    have ha2 := sq_nonneg (C.a v)
    have h1 : C.a v / 8 * C.c (v - s) ≤ C.a v / 8 * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h1' : C.a v ^ 2 / 16 * C.c (v - s) ≤ C.a v ^ 2 / 16 * (C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b3 b5 h1 h1' ⊢
    have h2 : |C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z)| ≤ C.a v / 8 * u := by
      rw [abs_mul, abs_of_nonneg hμ0]
      have := mul_le_mul_of_nonneg_left b3 hμ0
      have := mul_le_mul_of_nonneg_right n3 hu; linarith
    have h3 : |C.μ' (v - s) * H.h (C.θ (v - s)) (lam • x - z)| ≤ C.a v ^ 2 / 16 * u := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left b3 (abs_nonneg (C.μ' (v - s)))
      have := mul_le_mul_of_nonneg_right n4 hu; linarith
    have h4 : |C.μ (v - s) ^ 2 * H.hh (C.θ (v - s)) (lam • x - z)| ≤ C.a v ^ 2 / 16 * u := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have := mul_le_mul_of_nonneg_left b5 (sq_nonneg (C.μ (v - s)))
      have := mul_le_mul_of_nonneg_right n5 hu; linarith
    have h5 : |(C.ε₂ (v - s) + C.ε₁ (v - s) ^ 2) * u| ≤ C.a v ^ 2 / 2 * u := by
      rw [abs_mul, abs_of_nonneg hu]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) hu
      have := pow_le_pow_left₀ (abs_nonneg _) k1 2
      rw [abs_of_nonneg (sq_nonneg (C.ε₁ (v - s)))]; rw [sq_abs] at this; linarith
    have h6 : |2 * C.ε₁ (v - s) * (C.c₁ (v - s) - C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z))| ≤ C.a v ^ 2 / 4 * u := by
      rw [abs_mul, abs_mul, abs_two]
      have h7 := (abs_sub (C.c₁ (v - s)) (C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z))).trans
        (show _ ≤ C.a v / 4 * u by linarith)
      have h8 := mul_le_mul (mul_le_mul_of_nonneg_left k1 zero_le_two) h7 (abs_nonneg _) (by linarith)
      linarith
    have h9 := (abs_add_le ((C.ε₂ (v - s) + C.ε₁ (v - s) ^ 2) * u +
      2 * C.ε₁ (v - s) * (C.c₁ (v - s) - C.μ (v - s) * H.h (C.θ (v - s)) (lam • x - z)))
      (C.c₂ (v - s) - C.μ' (v - s) * H.h (C.θ (v - s)) (lam • x - z) +
        C.μ (v - s) ^ 2 * H.hh (C.θ (v - s)) (lam • x - z))).trans
      (add_le_add (abs_add_le _ _) ((abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)))
    have h10 := mul_nonneg ha2 hu
    have h11 := mul_le_mul_of_nonneg_left (h9.trans (show _ ≤ C.a v ^ 2 * u by linarith)) hB
    linarith
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    simp only [ctr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b2 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB (sq_nonneg _))]
    have h2 := mul_le_mul_of_nonneg_left b2 (mul_nonneg hB (sq_nonneg lam))
    have h3 := mul_le_mul_of_nonneg_right n2 (mul_nonneg hB hu)
    linarith
  · have h := hN v x hv
    obtain ⟨hB, hu⟩ := key v x hv
    obtain ⟨r₁, r₂, r₃, r₄, r₅, p1, p4, b1, b2, b3, b4, b5, n1, n2, n3, n4, n5, n6, n7⟩ := h.bd
    have ha0 := h.a0; have hμ0 := h.μ0; have k1 := h.e1
    simp only [ctr]
    generalize b * Real.exp (C.ε (v - s)) = B at hB ⊢
    generalize C.c (v - s) + H.m (C.θ (v - s)) (lam • x - z) = u at hu b1 b4 ⊢
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h1 : ‖C.ε₁ (v - s) • H.G (C.θ (v - s)) (lam • x - z) - C.μ (v - s) • H.Gh (C.θ (v - s)) (lam • x - z)‖ ≤
        C.a v / 2 * (r₁ * u) + C.μ (v - s) * (r₄ * u) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hμ0]
      exact add_le_add (mul_le_mul k1 b1 (norm_nonneg _) (by linarith)) (mul_le_mul_of_nonneg_left b4 hμ0)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (B * lam))
    refine h3.trans ?_
    have h4 : (C.a v / 2 * (r₁ * u) + C.μ (v - s) * (r₄ * u)) ^ 2 ≤
        2 * (C.a v / 2 * (r₁ * u)) ^ 2 + 2 * (C.μ (v - s) * (r₄ * u)) ^ 2 := by
      nlinarith [sq_nonneg (C.a v / 2 * (r₁ * u) - C.μ (v - s) * (r₄ * u))]
    refine (mul_le_mul_of_nonneg_left h4 (sq_nonneg (B * lam))).trans ?_
    have h5 := mul_le_mul_of_nonneg_right n1 (mul_nonneg (sq_nonneg (C.a v)) (sq_nonneg (B * u)))
    have h6 := mul_le_mul_of_nonneg_right n6 (sq_nonneg (B * u))
    linarith

end Sink

end UniverseBirth
