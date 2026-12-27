/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointSimple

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
  (ha : Function.Semiconj A (frobenius m p τ a ℓ n) (frobenius m p υ a ℓ n))

include h ha

/-- A horizontal map vanishing on any residue vector is zero. -/
theorem eq_zero_of_apply_single_eq_zero (i : ZMod m)
    (hi : A (Pi.single i 1) = 0) : A = 0 := by
  rw [← LinearMap.ker_eq_top]
  refine eq_top_of_single_mem_of_stable p τ a ℓ n h ?_ (LinearMap.mem_ker.mpr hi)
  intro x hx
  rw [SetLike.mem_coe, LinearMap.mem_ker, ha x, LinearMap.mem_ker.mp hx, map_zero]

/-- The coefficient of degree `m k + j` can occur only in the annihilator
of the corresponding difference of endpoint multipliers. -/
theorem resonance_mul_coeff_eq_zero (j : ZMod m) (k : ℤ) :
    (↑(p ^ ((m : ℤ) * k + j.val)) * (υ : R) - τ) *
      (A (Pi.single 0 1) j).coeff k = 0 := by
  let d := (a - 1) * (m - 1 : ℤ) / 2
  have he : (unitX ^ (-a) : R⸨X⸩ˣ) •
      (frobenius m p υ a ℓ n)^[m] (A (Pi.single 0 1)) =
      (↑(p ^ d) * (τ : R)) • A (Pi.single 0 1) := by
    rw [← ha.iterate_right m, ← A.map_smul_of_tower, ← monomial_val τ n (0 : ZMod m),
      iterate_frobenius_monomial p τ a ℓ n h, A.map_smul_of_tower]
    simp [d]
  have hj := congrFun he j
  rw [iterate_frobenius_apply p υ a ℓ n h, Pi.smul_apply] at hj
  have hc := congrArg (fun x : R⸨X⸩ ↦ x.coeff k) hj
  simp only [coeff_smul, smul_eq_mul, coeff_rescale, ← zpow_natCast, ← zpow_mul,
    zpow_add, Units.val_mul] at hc
  apply (p ^ d).isUnit.isRegular.left.mul_left_eq_zero_iff.mp
  rw [zpow_add, Units.val_mul]
  change ↑(p ^ (j.val : ℤ)) * ↑(p ^ d) * (υ : R) * _ = _ at hc
  linear_combination hc

/-- Horizontal maps between separated equal-slope blocks vanish, without
a reducedness assumption on the coefficient ring. -/
theorem eq_zero_of_separated
    (hs : ∀ t : ℤ, IsLeftRegular (↑(p ^ t) * (υ : R) - τ)) : A = 0 := by
  apply eq_zero_of_apply_single_eq_zero h ha 0
  ext j k
  exact (hs _).mul_left_eq_zero_iff.mp (resonance_mul_coeff_eq_zero h ha j k)

omit ha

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
  ext j k
  by_cases e : (m : ℤ) * k + j.val = 0
  · have hj : j = 0 := by
      simpa using congrArg (fun t : ℤ ↦ (t : ZMod m)) e
    subst j
    have hk : k = 0 := by simpa [NeZero.ne m] using e
    subst k
    simp [B, C_apply, r]
  · have he := resonance_mul_coeff_eq_zero h hb j k
    rw [← sub_one_mul] at he
    exact ((hp _ e).mul τ.isUnit.isRegular.left).mul_left_eq_zero_iff.mp he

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

omit h [NeZero m] in
private theorem coord_single {ι : Type*} [DecidableEq ι] (u : ι → Rˣ) (j : ι)
    (x : ZMod m → R⸨X⸩) :
    (fun i ↦ frobenius m p (u i) a ℓ n ((Pi.single j x : ι → ZMod m → R⸨X⸩) i)) =
      Pi.single j (frobenius m p (u j) a ℓ n x) := by
  funext i
  by_cases e : i = j <;> simp [e]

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
      exact congrFun ((congrArg B (coord_single u j x).symm).trans (hB (Pi.single j x))) i
    let D : Matrix κ ι R := fun i j ↦ (A i j (Pi.single 0 1) 0).coeff 0
    have hz (i j) (hne : v i ≠ u j) := eq_zero_of_separated h (hA i j) (hs i j hne)
    have hd (i j) (hne : v i ≠ u j) : D i j = 0 := by simp [D, hz i j hne]
    refine ⟨D, ⟨hd, ?_⟩, ?_⟩
    · intro x i
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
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
      have he := hE (Pi.single j (Pi.single 0 1)) i
      simp only [D, A, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
      rw [he, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · simp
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
    apply Matrix.ext_of_mulVec_single
    intro i
    have hh := hL (Pi.single i 1)
    rw [frobenius_eq_mulVec, frobenius_eq_mulVec] at hh
    simp only [← Matrix.mulVec_mulVec]
    change X.mulVec (V.mulVec _) = U.mulVec ((X.map (rescale p)).mulVec _)
    have ht : rescale p ∘ (Pi.single i (1 : R⸨X⸩) : ZMod d → R⸨X⸩) = Pi.single i 1 := by
      ext j : 1
      simp [Pi.single_apply, apply_ite (rescale p)]
    rw [ht] at hh
    unfold X V U
    rw [LinearMap.toMatrix'_mulVec, hh, Matrix.mulVec_single_one]
    congr 1
  have hV : IsUnit V := isUnit_cyclicMonomialMatrix _ _
  apply LinearMap.toMatrix'.injective
  rw [map_zero]
  apply (sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv_bijective a b
    (weight υ a ℓ n) (weight τ b r s) p hne).injective
  change X - U * X.map (rescale p) * V⁻¹ = 0 - U * (0 : Matrix _ _ _).map (rescale p) * V⁻¹
  rw [← he, Matrix.mul_nonsing_inv_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
  simp

end QPainleve.EndpointBlock
