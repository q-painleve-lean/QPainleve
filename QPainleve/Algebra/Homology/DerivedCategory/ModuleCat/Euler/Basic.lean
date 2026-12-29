/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.EulerSum
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Euler characteristic in the derived category of modules

Use the Euler characteristic of the graded cohomology. As with the
Euler characteristic of complexes, the definition uses totalized ranks
and a finite sum over the support. Its numerical interpretation requires
finite-dimensional cohomology and bounded support.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module

universe u w

namespace DerivedCategory

variable {R : Type*} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {X Y : DerivedCategory (ModuleCat.{u} R)}

local notation "H" => homologyFunctor (ModuleCat R)

/-- The Euler characteristic of the cohomology of a derived object. -/
def homologyEulerChar (X : DerivedCategory (ModuleCat.{u} R)) : ℤ :=
  GradedObject.eulerChar (ComplexShape.up ℤ) fun i ↦ (H i).obj X

theorem homologyEulerChar_def (X : DerivedCategory (ModuleCat.{u} R)) :
    homologyEulerChar X = GradedObject.eulerChar (ComplexShape.up ℤ) (fun i ↦ (H i).obj X) :=
  (rfl)

/-- The Euler characteristic is the alternating cohomology sum for the rank function. -/
theorem homologyEulerChar_eq_homologyEulerSum (X : DerivedCategory (ModuleCat.{u} R)) :
    homologyEulerChar X = homologyEulerSum (fun M : ModuleCat.{u} R ↦ (finrank R M : ℤ)) X := by
  rw [homologyEulerSum_def]
  apply finsum_congr
  intro i
  rw [smul_eq_mul]
  rfl

theorem homologyEulerChar_eq_of_iso (e : X ≅ Y) :
    homologyEulerChar X = homologyEulerChar Y := by
  rw [homologyEulerChar_eq_homologyEulerSum, homologyEulerChar_eq_homologyEulerSum]
  exact homologyEulerSum_eq_of_iso (P := ⊤)
    (fun e _ ↦ congrArg (Nat.cast : ℕ → ℤ) e.toLinearEquiv.finrank_eq) e
    ((homologyIn_iff X).mpr fun _ ↦ trivial)

@[simp] theorem homologyEulerChar_Q_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    homologyEulerChar (Q.obj K) = K.homologyEulerChar := by
  apply finsum_congr
  intro i
  exact congrArg (fun n : ℕ ↦ ((ComplexShape.up ℤ).χ i : ℤ) * n)
    (((homologyFunctorFactors (ModuleCat R) i).app K).toLinearEquiv.finrank_eq)

/-- Shifting a derived object multiplies its Euler characteristic by the parity sign. -/
@[simp] theorem homologyEulerChar_shift (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    homologyEulerChar (X⟦n⟧) = (n.negOnePow : ℤ) * homologyEulerChar X := by
  rw [homologyEulerChar_eq_homologyEulerSum, homologyEulerChar_eq_homologyEulerSum,
    ← smul_eq_mul]
  exact homologyEulerSum_shift (P := ⊤)
    (fun e _ ↦ congrArg (Nat.cast : ℕ → ℤ) e.toLinearEquiv.finrank_eq)
    ((homologyIn_iff X).mpr fun _ ↦ trivial) n

/-- Over the zero ring each totalized rank is one. The alternating family
has infinite support, hence its finitely supported sum is zero. -/
@[simp, nontriviality] theorem homologyEulerChar_of_subsingleton [Subsingleton R]
    (X : DerivedCategory (ModuleCat.{u} R)) : homologyEulerChar X = 0 := by
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((H i).obj X)) = 0
  apply finsum_of_infinite_support
  simp [Function.support, Module.finrank_subsingleton, Set.infinite_univ]

/-- For a complex concentrated in nonnegative degrees the alternating sum
over all integers can be computed over the natural numbers. -/
theorem homologyEulerChar_eq_finsum_nat_of_isGE_zero
    (K : DerivedCategory (ModuleCat.{u} R)) [K.IsGE 0] :
    homologyEulerChar K = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      finrank R ((homologyFunctor (ModuleCat R) n).obj K) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [homologyEulerChar_of_subsingleton, eq_comm]
    apply finsum_of_infinite_support
    simp [Function.support, Module.finrank_subsingleton, Set.infinite_univ]
  let f (i : ℤ) := (i.negOnePow : ℤ) * finrank R ((homologyFunctor (ModuleCat R) i).obj K)
  rw [homologyEulerChar_def]
  change (∑ᶠ i, f i) = _
  rw [← TauCeti.finsum_comp_eq_of_injective (Nat.cast_injective (R := ℤ)) f (by
    intro i hi
    have h : i < 0 := lt_of_not_ge fun h ↦ hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    simp [f, ModuleCat.finrank_eq_zero_of_isZero (isZero_of_isGE K 0 i h)])]
  exact finsum_congr fun n ↦ by simp only [f, Int.coe_negOnePow_natCast]

theorem homologyEulerChar_eq_sum [Nontrivial R]
    (X : DerivedCategory (ModuleCat.{u} R)) (s : Finset ℤ)
    (h : ∀ i ∉ s, IsZero ((H i).obj X)) :
    homologyEulerChar X = ∑ i ∈ s, (i.negOnePow : ℤ) * finrank R ((H i).obj X) := by
  refine GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset (ComplexShape.up ℤ)
    (fun i ↦ (H i).obj X) s ((GradedObject.finrankSupport_subset_iff _ _).mpr ?_)
  exact fun i hi ↦ ModuleCat.finrank_eq_zero_of_isZero (h i hi)

@[simp] theorem homologyEulerChar_of_isZero (h : IsZero X) :
    homologyEulerChar X = 0 := by
  nontriviality R
  rw [homologyEulerChar_eq_homologyEulerSum]
  exact homologyEulerSum_eq_zero_of_isZero
    (fun h ↦ by rw [ModuleCat.finrank_eq_zero_of_isZero h, Nat.cast_zero]) h

open scoped ZeroObject in
@[simp] theorem homologyEulerChar_zero :
    homologyEulerChar (0 : DerivedCategory (ModuleCat.{u} R)) = 0 :=
  homologyEulerChar_of_isZero (isZero_zero _)

@[simp] theorem homologyEulerChar_singleFunctor_obj [Nontrivial R]
    (M : ModuleCat.{u} R) (d : ℤ) :
    homologyEulerChar ((singleFunctor (ModuleCat R) d).obj M) =
      (d.negOnePow : ℤ) * finrank R M := by
  rw [homologyEulerChar_eq_homologyEulerSum, ← smul_eq_mul]
  exact homologyEulerSum_singleFunctor (P := ⊤)
    (fun h ↦ by rw [ModuleCat.finrank_eq_zero_of_isZero h, Nat.cast_zero])
    (fun e _ ↦ congrArg (Nat.cast : ℕ → ℤ) e.toLinearEquiv.finrank_eq) d (M := M) trivial

/-- Two consecutive degrees contribute with opposite signs. -/
theorem homologyEulerChar_of_two_degrees (X : DerivedCategory (ModuleCat.{u} R)) (d : ℤ)
    (h : ∀ i, i ≠ d → i ≠ d + 1 → IsZero ((H i).obj X)) :
    homologyEulerChar X = (d.negOnePow : ℤ) *
      ((finrank R ((H d).obj X) : ℤ) - finrank R ((H (d + 1)).obj X)) := by
  nontriviality R
  rw [homologyEulerChar_eq_sum X {d, d + 1} (by simpa using h)]
  simp [Int.negOnePow_succ, mul_add, sub_eq_add_neg]

end DerivedCategory
