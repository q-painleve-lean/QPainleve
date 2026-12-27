/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
import TauCeti.LinearAlgebra.Pi.Blocks
import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.Horizontal.Basic
import TauCeti.LinearAlgebra.Matrix.SemilinearMap

/-!
# Horizontal morphisms between endpoint blocks

An arrow is determined by the image of the zeroth residue vector.
The full turn on that vector detects all possible resonances, including over
nonreduced rings. Regular differences of eigenvalues suffice.
-/

public section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommRing R] {m : ℕ} [NeZero m]
  {p τ υ : Rˣ} {a ℓ n : ℤ}

variable {A : (ZMod m → R⸨X⸩) →ₗ[R⸨X⸩] (ZMod m → R⸨X⸩)} (h : (m : ℤ) * ℓ + a * n = 1)
  {r s : ℤ} (hslope : (m : ℤ) * r + a * s = 1)
  (ha : Function.Semiconj A (frobenius m p τ a ℓ n) (frobenius m p υ a r s))

include h ha

/-- A horizontal map vanishing on any residue vector is zero. -/
theorem eq_zero_of_apply_single_eq_zero (i : ZMod m)
    (hi : A (Pi.single i 1) = 0) : A = 0 := by
  rw [← LinearMap.ker_eq_top]
  refine eq_top_of_single_mem_of_stable p τ a ℓ n h ?_ (LinearMap.mem_ker.mpr hi)
  intro x hx
  rw [SetLike.mem_coe, LinearMap.mem_ker, ha x, LinearMap.mem_ker.mp hx, map_zero]

include hslope

private theorem full_turn_row (j : ZMod m) :
    rescale (p ^ m) (A (Pi.single 0 1) j) * single 0 (↑(p ^ j.val) * (υ : R)) =
      single 0 (τ : R) * A (Pi.single 0 1) j := by
  let d := (a - 1) * (m - 1 : ℤ) / 2
  have he : (unitX ^ (-a) : R⸨X⸩ˣ) •
      (frobenius m p υ a r s)^[m] (A (Pi.single 0 1)) =
      (↑(p ^ d) * (τ : R)) • A (Pi.single 0 1) := by
    rw [← ha.iterate_right m, ← A.map_smul_of_tower, ← monomial_val τ n (0 : ZMod m),
      iterate_frobenius_monomial p τ a ℓ n h, A.map_smul_of_tower]
    simp [d]
  have hj := congrFun he j
  rw [iterate_frobenius_apply p υ a r s hslope, Pi.smul_apply] at hj
  rw [mul_comm, single_zero_mul_eq_smul, single_zero_mul_eq_smul,
    ← (p ^ d).isUnit.smul_left_cancel, ← mul_smul, ← mul_smul]
  rw [zpow_add, zpow_natCast, Units.val_mul, mul_comm _ (↑(p ^ d) : R), mul_assoc] at hj
  exact hj

/-- The coefficient of degree `m k + j` can occur only in the annihilator
of the corresponding difference of endpoint multipliers. -/
theorem resonance_mul_coeff_eq_zero (j : ZMod m) (k : ℤ) :
    (↑(p ^ ((m : ℤ) * k + j.val)) * (υ : R) - τ) *
      (A (Pi.single 0 1) j).coeff k = 0 := by
  have hc := (rescale_mul_single_eq_single_mul_iff (fun h ↦ (lt_irrefl _ h).elim)
    (fun h ↦ (lt_irrefl _ h).elim) |>.mp (full_turn_row h hslope ha j)).2 rfl k
  rw [sub_mul, sub_eq_zero, zpow_add, zpow_mul, zpow_natCast, zpow_natCast,
    Units.val_mul, mul_assoc _ _ (υ : R)]
  exact hc

/-- Horizontal maps between separated equal-slope blocks vanish, without
a reducedness assumption on the coefficient ring. -/
theorem eq_zero_of_separated
    (hs : ∀ t : ℤ, IsLeftRegular (↑(p ^ t) * (υ : R) - τ)) : A = 0 := by
  apply eq_zero_of_apply_single_eq_zero h ha 0
  ext j k
  exact (hs _).mul_left_eq_zero_iff.mp (resonance_mul_coeff_eq_zero h hslope ha j k)

omit ha hslope

variable (ha' : Function.Semiconj A (frobenius m p τ a ℓ n) (frobenius m p τ a ℓ n))
  (hp : ∀ t : ℤ, t ≠ 0 → IsLeftRegular ((↑(p ^ t) : R) - 1))

include ha' hp in
/-- Each horizontal endomorphism is the constant scalar read off at the
zeroth coefficient of the zeroth residue. -/
theorem eq_constant_of_semiconj :
    A = (C ((A (Pi.single 0 1) 0).coeff 0) : R⸨X⸩) • 1 := by
  let r := (A (Pi.single 0 1) 0).coeff 0
  let B : (ZMod m → R⸨X⸩) →ₗ[R⸨X⸩] (ZMod m → R⸨X⸩) := A - (C r : R⸨X⸩) • 1
  have hb : Function.Semiconj B (frobenius m p τ a ℓ n) (frobenius m p τ a ℓ n) := by
    intro x
    simp [B, ha' x]
  apply sub_eq_zero.mp
  apply eq_zero_of_apply_single_eq_zero h hb 0
  let Y : Matrix Unit (ZMod m) R⸨X⸩ := fun _ j ↦ B (Pi.single 0 1) j
  have hr (j : ZMod m) (k : ℤ) (hk : k ≠ 0 ∨ j ≠ 0) :
      IsLeftRegular (↑((p ^ m) ^ k) * (↑(p ^ j.val) * (τ : R)) - τ) := by
    have hn : (m : ℤ) * k + j.val ≠ 0 := by
      intro e
      have hj : j = 0 := by simpa using congrArg (fun t : ℤ ↦ (t : ZMod m)) e
      subst j
      simp [show k = 0 by simpa [NeZero.ne m] using e] at hk
    rw [← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_mul,
      ← zpow_natCast, ← zpow_add, ← sub_one_mul]
    exact (hp _ hn).mul τ.isUnit.isRegular.left
  obtain ⟨D, hD⟩ := (map_rescale_mul_diagonal_single_eq_iff_of_nonresonant
    (Y := Y) (p := p ^ m) (A := fun _ ↦ (τ : R)) (B := fun j ↦ ↑(p ^ j.val) * (τ : R))
    (u := fun _ ↦ 0) (v := fun _ ↦ 0)
    (fun _ _ h ↦ (lt_irrefl _ h).elim) (fun _ _ h ↦ (lt_irrefl _ h).elim)
    (fun _ _ ↦ 0) (fun _ j _ k hk ↦ hr j k (.inl hk))).mp (by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      exact full_turn_row h h hb j)
  funext j
  obtain ⟨he, -, hz⟩ := hD () j
  change Y () j = 0
  rw [he]
  by_cases hj : j = 0
  · subst j
    have hc := congrArg (fun x : R⸨X⸩ ↦ x.coeff 0) he
    simp [Y, B, C_apply, r] at hc
    simp [← hc]
  · simp [(hr j 0 (.inr hj)).mul_left_eq_zero_iff.mp hz]

include hp in
/-- The horizontal endomorphisms are exactly the constants, uniquely, on
every coefficient ring with regular nontrivial dilation differences. -/
theorem semiconj_iff_existsUnique_constant :
    Function.Semiconj A (frobenius m p τ a ℓ n) (frobenius m p τ a ℓ n) ↔
      ∃! r : R, A = (C r : R⸨X⸩) • 1 := by
  constructor
  · intro hA
    refine ⟨_, eq_constant_of_semiconj h hA hp, fun r hr ↦ ?_⟩
    rw [hr]
    simp [C_apply]
  · rintro ⟨r, rfl, _⟩ x
    simp

variable {ι κ : Type*} [Fintype ι] (u : ι → Rˣ) (v : κ → Rˣ)
  (B : (ι → ZMod m → R⸨X⸩) →ₗ[R⸨X⸩] (κ → ZMod m → R⸨X⸩))

include hp in
/-- For sums of blocks of a common primitive slope, horizontal maps are
precisely the constant matrices supported on pairs of equal labels. -/
theorem semiconj_iff_existsUnique_matrix
    (hs : ∀ i j, v i ≠ u j → ∀ t : ℤ, IsLeftRegular (↑(p ^ t) * (v i : R) - u j)) :
    Function.Semiconj B (fun x j ↦ frobenius m p (u j) a ℓ n (x j))
      (fun x i ↦ frobenius m p (v i) a ℓ n (x i)) ↔
    ∃! D : Matrix κ ι R, (∀ i j, v i ≠ u j → D i j = 0) ∧
      ∀ x i, B x i = ∑ j, D i j • x j := by
  classical
  constructor
  · intro hB
    let A (i : κ) (j : ι) := (LinearMap.proj i) ∘ₗ B ∘ₗ (LinearMap.single _ _ j)
    have hA (i : κ) (j : ι) : Function.Semiconj (A i j)
        (frobenius m p (u j) a ℓ n) (frobenius m p (v i) a ℓ n) := by
      intro x
      have he := Pi.single_op (fun i ↦ ⇑(frobenius m p (u i) a ℓ n)) (fun _ ↦ map_zero _) j x
      exact congrFun ((congrArg B he).trans (hB (Pi.single j x))) i
    let D : Matrix κ ι R := fun i j ↦ (A i j (Pi.single 0 1) 0).coeff 0
    have hz (i j) (hne : v i ≠ u j) := eq_zero_of_separated h h (hA i j) (hs i j hne)
    have hd (i j) (hne : v i ≠ u j) : D i j = 0 := by simp [D, hz i j hne]
    refine ⟨D, ⟨hd, ?_⟩, ?_⟩
    · intro x i
      have hblocks : LinearMap.ofBlocks (fun j i ↦ A i j) = B :=
        LinearMap.ofBlocks_proj_comp_comp_single B
      rw [← hblocks, LinearMap.ofBlocks_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change A i j (x j) = D i j • x j
      by_cases e : v i = u j
      · have ht := hA i j
        rw [e] at ht
        rw [eq_constant_of_semiconj h ht hp]
        funext k
        simp [D]
      · simp [hd i j e, hz i j e]
    · rintro E ⟨_, hE⟩
      ext i j
      let C' (j : ι) (i : κ) : Module.End R⸨X⸩ (ZMod m → R⸨X⸩) :=
        (C (E i j) : R⸨X⸩) • 1
      have he : B = LinearMap.ofBlocks C' := by
        apply LinearMap.ext
        intro x
        funext i
        rw [hE, LinearMap.ofBlocks_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        funext k
        simp [C']
      have ht : A i j = C' j i := by
        unfold A
        rw [he, LinearMap.proj_comp_ofBlocks_comp_single]
      simp [D, ht, C', C_apply]
  · rintro ⟨D, ⟨hd, he⟩, _⟩ x
    funext i
    simp only [he, map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : v i = u j
    · rw [h]
    · simp [hd i j h]

omit h in
/-- There are no horizontal maps between blocks of unequal slopes, even
before imposing primitivity or any conditions on the dilation. -/
theorem eq_zero_of_slope_ne {d : ℕ} [NeZero d] {b r s : ℤ}
    {L : (ZMod d → R⸨X⸩) →ₗ[R⸨X⸩] (ZMod m → R⸨X⸩)}
    (hL : Function.Semiconj L (frobenius d p τ b r s) (frobenius m p υ a ℓ n))
    (hne : (a : ℚ) / m ≠ (b : ℚ) / d) : L = 0 := by
  let X := LinearMap.toMatrix' L
  let U := cyclicMonomialMatrix (m := m) a (weight υ a ℓ n)
  let V := cyclicMonomialMatrix (m := d) b (weight τ b r s)
  have he : X * V = U * X.map (rescale p) := by
    let σ := (rescale p : R⸨X⸩ →+* R⸨X⸩)
    have ht := (LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq
      (Φ := V.mulVecSemilinear σ) (Ψ := U.mulVecSemilinear σ)
      (e := Pi.basisFun _ _) (f := Pi.basisFun _ _) L).mp (fun x ↦ by
        rw [Matrix.mulVecSemilinear_apply, Matrix.mulVecSemilinear_apply]
        simpa only [frobenius_eq_mulVec] using! hL x)
    simpa only [Matrix.toMatrix_basisFun_mulVecSemilinear, LinearMap.toMatrix_eq_toMatrix']
      using! ht
  have hV : IsUnit V := isUnit_cyclicMonomialMatrix _ _
  apply LinearMap.toMatrix'.injective
  rw [map_zero]
  apply (sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv_bijective a b
    (weight υ a ℓ n) (weight τ b r s) p hne).injective
  change X - U * X.map (rescale p) * V⁻¹ = 0 - U * (0 : Matrix _ _ _).map (rescale p) * V⁻¹
  rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
  simp

omit h in
/-- Distinct labels admit no horizontal maps. Only pairs with equal slopes
require separation, and the two Bézout choices may be independent. -/
theorem eq_zero_of_distinct_labels {d : ℕ} [NeZero d] {b r s : ℤ}
    (hu : (m : ℤ) * ℓ + a * n = 1) (hv : (d : ℤ) * r + b * s = 1)
    (hs : (a : ℚ) / m = (b : ℚ) / d → ∀ t : ℤ, IsLeftRegular (↑(p ^ t) * (υ : R) - τ))
    {L : (ZMod d → R⸨X⸩) →ₗ[R⸨X⸩] (ZMod m → R⸨X⸩)}
    (hL : Function.Semiconj L (frobenius d p τ b r s) (frobenius m p υ a ℓ n)) :
    L = 0 := by
  by_cases e : (a : ℚ) / m = (b : ℚ) / d
  · have hm : IsCoprime a (m : ℤ) := ⟨n, ℓ, by linear_combination hu⟩
    have hd : IsCoprime b (d : ℤ) := ⟨s, r, by linear_combination hv⟩
    obtain ⟨rfl, he⟩ := Rat.div_int_inj (Int.natCast_pos.mpr (NeZero.pos m))
      (Int.natCast_pos.mpr (NeZero.pos d))
      (Int.isCoprime_iff_nat_coprime.mp hm) (Int.isCoprime_iff_nat_coprime.mp hd)
      (by simpa using e)
    obtain rfl := Int.ofNat_injective he
    exact eq_zero_of_separated hv hu hL (hs e)
  · exact eq_zero_of_slope_ne hL e

end QPainleve.EndpointBlock
