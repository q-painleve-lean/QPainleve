/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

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

theorem homologyEulerChar_eq_of_iso (e : X ≅ Y) :
    homologyEulerChar X = homologyEulerChar Y :=
  finsum_congr fun i ↦ by rw [((H i).mapIso e).toLinearEquiv.finrank_eq]

@[simp] theorem homologyEulerChar_Q_obj (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    homologyEulerChar (Q.obj K) = K.homologyEulerChar := by
  apply finsum_congr
  intro i
  exact congrArg (fun n : ℕ ↦ ((ComplexShape.up ℤ).χ i : ℤ) * n)
    (((homologyFunctorFactors (ModuleCat R) i).app K).toLinearEquiv.finrank_eq)

/-- Shifting a derived object multiplies its Euler characteristic by the parity sign. -/
@[simp] theorem homologyEulerChar_shift (X : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    homologyEulerChar (X⟦n⟧) = (n.negOnePow : ℤ) * homologyEulerChar X := by
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((H i).obj (X⟦n⟧))) =
    (n.negOnePow : ℤ) * ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((H i).obj X)
  rw [mul_finsum, ← finsum_comp_equiv (Equiv.addLeft (-n))]
  refine finsum_congr fun i ↦ ?_
  have e : (H (-n + i)).obj (X⟦n⟧) ≅ (H i).obj X :=
    ((H 0).shiftIso n (-n + i) i (by lia)).app X
  rw [Equiv.coe_addLeft, e.toLinearEquiv.finrank_eq, Int.negOnePow_add, Int.negOnePow_neg,
    Units.val_mul, mul_assoc]

/-- Over the zero ring each totalized rank is one. The alternating family
has infinite support, hence its finitely supported sum is zero. -/
@[simp, nontriviality] theorem homologyEulerChar_of_subsingleton [Subsingleton R]
    (X : DerivedCategory (ModuleCat.{u} R)) : homologyEulerChar X = 0 := by
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) * finrank R ((H i).obj X)) = 0
  apply finsum_of_infinite_support
  simp [Function.support, Module.finrank_subsingleton, Set.infinite_univ]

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
  rw [homologyEulerChar_eq_sum X ∅ (fun i _ ↦ (H i).map_isZero h), Finset.sum_empty]

open scoped ZeroObject in
@[simp] theorem homologyEulerChar_zero :
    homologyEulerChar (0 : DerivedCategory (ModuleCat.{u} R)) = 0 :=
  homologyEulerChar_of_isZero (isZero_zero _)

@[simp] theorem homologyEulerChar_singleFunctor_obj [Nontrivial R]
    (M : ModuleCat.{u} R) (d : ℤ) :
    homologyEulerChar ((singleFunctor (ModuleCat R) d).obj M) =
      (d.negOnePow : ℤ) * finrank R M := by
  rw [homologyEulerChar_eq_sum _ {d} (fun i hi ↦
    isZero_homologyFunctor_obj_singleFunctor_obj M (by simpa using hi)),
    Finset.sum_singleton]
  exact congrArg (fun n : ℕ ↦ (d.negOnePow : ℤ) * n)
    (((singleFunctorCompHomologyFunctorIso _ d).app M).toLinearEquiv.finrank_eq)

/-- Two consecutive degrees contribute with opposite signs. -/
theorem homologyEulerChar_of_two_degrees (X : DerivedCategory (ModuleCat.{u} R)) (d : ℤ)
    (h : ∀ i, i ≠ d → i ≠ d + 1 → IsZero ((H i).obj X)) :
    homologyEulerChar X = (d.negOnePow : ℤ) *
      ((finrank R ((H d).obj X) : ℤ) - finrank R ((H (d + 1)).obj X)) := by
  nontriviality R
  rw [homologyEulerChar_eq_sum X {d, d + 1} (by simpa using h)]
  simp [Int.negOnePow_succ, mul_add, sub_eq_add_neg]

end DerivedCategory
