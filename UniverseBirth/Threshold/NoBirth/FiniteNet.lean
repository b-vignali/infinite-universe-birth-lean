/-
Copyright (c) 2026 Benoit Vignali. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benoit Vignali
-/
module

public import UniverseBirth.Threshold.NoBirth.BarrierOutline

/-!
# Finite nets

Spacetime is cut into cubes. In each cube that meets `s` one point of `s` is chosen, and the pattern of a
function is the list of its rounded values at these points. Two functions with the same pattern are
close on `s`. One function is kept for each pattern.
-/

@[expose] public section

open Set

namespace UniverseBirth

namespace JNet

/-- One representative for each value of `φ`. -/
lemma exists_representatives {α β : Type*} (φ : α → β) (P : Finset β) (H : Set α)
    (h : ∀ x ∈ H, φ x ∈ P) :
    ∃ G : Finset α, (∀ g ∈ G, g ∈ H) ∧ G.card ≤ P.card ∧ ∀ x ∈ H, ∃ g ∈ G, φ x = φ g := by
  classical
  obtain ⟨G, hG, hb⟩ := H.exists_subset_bijOn φ
  have hsub : φ '' H ⊆ P := by rintro _ ⟨x, hx, rfl⟩; exact h x hx
  have hf : G.Finite := Finite.of_injOn (hb.mapsTo.mono_right hsub) hb.injOn P.finite_toSet
  refine ⟨hf.toFinset, fun g hg => hG (hf.mem_toFinset.1 hg), ?_, fun x hx => ?_⟩
  · refine Finset.card_le_card_of_injOn φ (fun g hg => ?_) (fun a ha b hb' hab => ?_)
    · exact hsub (hb.mapsTo (hf.mem_toFinset.1 hg))
    · exact hb.injOn (hf.mem_toFinset.1 ha) (hf.mem_toFinset.1 hb') hab
  · obtain ⟨g, hg, hgx⟩ := hb.surjOn ⟨x, hx, rfl⟩
    exact ⟨g, hf.mem_toFinset.2 hg, hgx.symm⟩

variable {d : ℕ}

/-- The cube of side `δ` that contains `z`. -/
noncomputable def cube (δ : ℝ) (z : Mink d) : ℤ × (Fin d → ℤ) := (⌊z.t / δ⌋, fun i => ⌊z.x i / δ⌋)

/-- The cubes with indices at most `R`. -/
def cubes (d R : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  Finset.Icc (-(R : ℤ)) R ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) R

lemma card_cubes (R : ℕ) : (cubes d R).card = (2 * R + 1) ^ (d + 1) := by
  have h : (Finset.Icc (-(R : ℤ)) R).card = 2 * R + 1 := by rw [Int.card_Icc]; omega
  rw [cubes, Finset.card_product, Fintype.card_piFinset_const, h, pow_succ, mul_comm]

lemma floor_mem {x : ℝ} {R : ℕ} (h : |x| ≤ R) : ⌊x⌋ ∈ Finset.Icc (-(R : ℤ)) R := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine Finset.mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; exact h1), ?_⟩
  exact_mod_cast (Int.floor_le x).trans h2

lemma abs_t_le (z : Mink d) : |z.t| ≤ ‖z‖ := le_max_left ‖z.1‖ ‖z.2‖

lemma norm_x_le (z : Mink d) : ‖z.x‖ ≤ ‖z‖ := le_max_right ‖z.1‖ ‖z.2‖

lemma cube_mem {δ : ℝ} (hδ : 0 < δ) {R : ℕ} {z : Mink d} (hz : ‖z‖ / δ ≤ R) :
    cube δ z ∈ cubes d R := by
  have h : ∀ x : ℝ, |x| ≤ ‖z‖ → ⌊x / δ⌋ ∈ Finset.Icc (-(R : ℤ)) R := fun x hx => by
    refine floor_mem ?_
    rw [abs_div, abs_of_pos hδ]
    exact (div_le_div_of_nonneg_right hx hδ.le).trans hz
  refine Finset.mem_product.2 ⟨h _ (abs_t_le z), Fintype.mem_piFinset.2 fun i => h _ ?_⟩
  exact (PiLp.norm_apply_le z.x i).trans (norm_x_le z)

/-- Two points of a cube are close. -/
lemma norm_sub_le {δ : ℝ} (hδ : 0 < δ) {z w : Mink d} (h : cube δ z = cube δ w) :
    ‖z - w‖ ≤ (d + 1) * δ := by
  have key : ∀ x y : ℝ, ⌊x / δ⌋ = ⌊y / δ⌋ → |x - y| ≤ δ := fun x y hxy => by
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
    exact h1.le
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine max_le ?_ ?_
  · refine (key z.t w.t (congrArg Prod.fst h)).trans ?_
    nlinarith
  · change ‖z.x - w.x‖ ≤ _
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc ∑ i, ‖(z.x - w.x) i‖ ^ 2 ≤ ∑ _i : Fin d, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _)
            (key (z.x i) (w.x i) (congrFun (congrArg Prod.snd h) i)) 2
      _ = d * δ ^ 2 := by simp
      _ ≤ ((d + 1) * δ) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ)

/-- The number of patterns. -/
lemma count_le (d m : ℕ) {J : ℝ} (hJ : 1 ≤ J) (hJ' : 11 * (11 * ((d : ℝ) + 1)) ^ (d + 1) ≤ J) {R V : ℕ}
    (hR : (R : ℝ) ≤ 4 * (d + 1) * J ^ (3 * m) + 1) (hV : (V : ℝ) ≤ 4 * J ^ (2 * m) + 1) :
    (((2 * V + 1) ^ (2 * R + 1) ^ (d + 1) : ℕ) : ℝ) ≤ Real.exp (J ^ (2 * m + 3 * m * (d + 1) + 1)) := by
  have h1 : 1 ≤ J ^ (3 * m) := one_le_pow₀ hJ
  have h2 : 1 ≤ J ^ (2 * m) := one_le_pow₀ hJ
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h3 : 2 * (V : ℝ) + 1 ≤ Real.exp (11 * J ^ (2 * m)) := by
    linarith [Real.add_one_le_exp (11 * J ^ (2 * m))]
  have h4 : 2 * (R : ℝ) + 1 ≤ 11 * (d + 1) * J ^ (3 * m) := by nlinarith
  push_cast
  calc (2 * (V : ℝ) + 1) ^ (2 * R + 1) ^ (d + 1)
      ≤ Real.exp (11 * J ^ (2 * m)) ^ (2 * R + 1) ^ (d + 1) :=
        pow_le_pow_left₀ (by positivity) h3 _
    _ = Real.exp ((2 * (R : ℝ) + 1) ^ (d + 1) * (11 * J ^ (2 * m))) := by
        rw [← Real.exp_nat_mul]; push_cast; rfl
    _ ≤ Real.exp (J ^ (2 * m + 3 * m * (d + 1) + 1)) := Real.exp_le_exp.2 ?_
  calc (2 * (R : ℝ) + 1) ^ (d + 1) * (11 * J ^ (2 * m))
      ≤ (11 * (d + 1) * J ^ (3 * m)) ^ (d + 1) * (11 * J ^ (2 * m)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 _) (by positivity)
    _ = 11 * (11 * ((d : ℝ) + 1)) ^ (d + 1) * J ^ (2 * m + 3 * m * (d + 1)) := by
        rw [mul_pow _ (J ^ (3 * m)), ← pow_mul, pow_add]; ring
    _ ≤ J * J ^ (2 * m + 3 * m * (d + 1)) := mul_le_mul_of_nonneg_right hJ' (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- **Finite nets.** -/
theorem finiteNet (d : ℕ) : FiniteNet d := by
  classical
  intro m
  refine ⟨2 * m + 3 * m * (d + 1) + 1, max 2 (11 * (11 * ((d : ℝ) + 1)) ^ (d + 1)), le_max_left _ _,
    fun J hJ s hs H hH => ?_⟩
  have hJ1 : 1 ≤ J := by linarith [(le_max_left _ _).trans hJ]
  have hJ0 : 0 < J := by linarith
  have hd : (0 : ℝ) < d + 1 := by positivity
  set A := J ^ m with hA
  have hA0 : 0 < A := by positivity
  set δ := (4 * (d + 1) * A ^ 2)⁻¹ with hδd
  have hδ : 0 < δ := by positivity
  have hAδ : A * ((d + 1) * δ) = A⁻¹ / 4 := by rw [hδd]; field_simp
  set R := ⌈A / δ⌉₊
  set V := ⌈4 * A * A⌉₊
  -- a point of `s` in each cube that meets `s`
  let p : ℤ × (Fin d → ℤ) → Mink d := fun c => if h : ∃ z ∈ s, cube δ z = c then h.choose else 0
  have hp : ∀ z ∈ s, p (cube δ z) ∈ s ∧ cube δ (p (cube δ z)) = cube δ z := fun z hz => by
    have h : ∃ w ∈ s, cube δ w = cube δ z := ⟨z, hz, rfl⟩
    simp only [p, dite_eq_left h]
    exact h.choose_spec
  -- the pattern of a function
  let φ : (Mink d → ℝ) → (cubes d R → ℤ) := fun h c =>
    if p c ∈ s then ⌊4 * A * h (p c)⌋ else 0
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_representatives φ
    (Fintype.piFinset fun _ => Finset.Icc (-(V : ℤ)) V) H fun h hh => by
      refine Fintype.mem_piFinset.2 fun c => ?_
      simp only [φ]
      split_ifs with hc
      · refine floor_mem (le_trans ?_ (Nat.le_ceil _))
        rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * A)]
        exact mul_le_mul_of_nonneg_left ((hH h hh).1 _ hc) (by positivity)
      · exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  refine ⟨G, hG1, ?_, fun h hh => ?_⟩
  · have h1 : (Fintype.piFinset fun _ : cubes d R => Finset.Icc (-(V : ℤ)) V).card
        = (2 * V + 1) ^ (2 * R + 1) ^ (d + 1) := by
      have h2 : (Finset.Icc (-(V : ℤ)) V).card = 2 * V + 1 := by rw [Int.card_Icc]; omega
      rw [Fintype.card_piFinset, Finset.prod_const, h2, Finset.card_univ, Fintype.card_coe, card_cubes]
    rw [h1] at hG2
    refine (Nat.cast_le.2 hG2).trans (count_le d m hJ1 ((le_max_right _ _).trans hJ) ?_ ?_)
    · refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
      rw [hδd, div_inv_eq_mul, pow_mul', ← hA]; ring
    · refine (Nat.ceil_lt_add_one (by positivity)).le.trans_eq ?_
      rw [pow_mul', ← hA]; ring
  · obtain ⟨g, hg, hφ⟩ := hG3 h hh
    refine ⟨g, hg, fun z hz => ?_⟩
    obtain ⟨hw, hc⟩ := hp z hz
    have hmem : cube δ z ∈ cubes d R :=
      cube_mem hδ ((div_le_div_of_nonneg_right (hs z hz) hδ.le).trans (Nat.le_ceil _))
    have h1 := congrFun hφ ⟨cube δ z, hmem⟩
    simp only [φ, ite_eq_left hw] at h1
    set w := p (cube δ z)
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * A)] at h2
    have h3 : |h w - g w| ≤ A⁻¹ / 4 := by
      have : A⁻¹ / 4 = 1 / (4 * A) := by field_simp
      rw [this, le_div_iff₀ (by positivity)]; linarith
    have hzw : A * ‖z - w‖ ≤ A⁻¹ / 4 := by
      rw [← hAδ]; exact mul_le_mul_of_nonneg_left (norm_sub_le hδ hc.symm) hA0.le
    have h4 : |h z - h w| ≤ A⁻¹ / 4 := ((hH h hh).2 z hz w hw).trans hzw
    have h5 : |g z - g w| ≤ A⁻¹ / 4 := ((hH g (hG1 g hg)).2 z hz w hw).trans hzw
    have h6 : 0 < A⁻¹ := inv_pos.2 hA0
    rw [abs_le] at h3 h4 h5 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

end JNet

end UniverseBirth
