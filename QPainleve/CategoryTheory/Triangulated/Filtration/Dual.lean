/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Postcomposition
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits

/-! # Isolating a filtered coefficient by a dual object -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] {n : ℕ} {M : ComposableArrows C n}
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C]

namespace DistinguishedFactors

variable (T : M.DistinguishedFactors)
    {E : Fin n → C} (hE : ∀ j, (singleton (E j)).triangEnvelope (T.obj j))
    (i : Fin n) {F : C}
    (h₀ : ∀ d : ℤ, Subsingleton (M.left ⟶ F⟦d⟧))
    (h : ∀ j, j ≠ i → ∀ d : ℤ, Subsingleton (E j ⟶ F⟦d⟧))

private theorem leftOrthogonal_of_subsingleton {X : C}
    (hv : ∀ d : ℤ, Subsingleton (X ⟶ F⟦d⟧)) :
    (singleton F).triangEnvelope.leftOrthogonal X := by
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
  exact fun d a ↦ (hv d).elim a 0

include hE h in
/-- All other factors are invisible to the test object when the
corresponding generators are. -/
theorem leftOrthogonal_obj_of_ne {j : Fin n} (hj : j ≠ i) :
    (singleton F).triangEnvelope.leftOrthogonal (T.obj j) := by
  have he : (singleton (E j)).triangEnvelope ≤ (singleton F).triangEnvelope.leftOrthogonal := by
    rw [triangEnvelope_le_iff, singleton_le_iff]
    exact leftOrthogonal_of_subsingleton (h j hj)
  exact he _ (hE j)

variable (R : Type*) [Semiring R] [Linear R C] {f : E i ⟶ F}
    (hf : ∀ d : ℤ, Function.Bijective (fun g : E i ⟶ (E i)⟦d⟧ ↦ g ≫ f⟦d⟧'))

/-- Postcomposition with the test map on a single factor, followed by
extension through the filtration, computes the test on the whole object. -/
def dualHomLinearEquiv (d : ℤ) :
    (T.obj i ⟶ (E i)⟦d⟧) ≃ₗ[R] (M.right ⟶ F⟦d⟧) :=
  (postcompShiftLinearEquivOfTriangEnvelope R hf (hE i) d).trans
    (T.homLinearEquiv i (leftOrthogonal_of_subsingleton h₀)
      (fun _ hj ↦ T.leftOrthogonal_obj_of_ne hE i h hj) R
      ((singleton F).triangEnvelope.le_shift d _ ((singleton F).le_triangEnvelope _ (by simp))))

@[reassoc (attr := simp)]
theorem comp_dualHomLinearEquiv (d : ℤ) (g : T.obj i ⟶ (E i)⟦d⟧) :
    M.map (homOfLE (Fin.le_last i.succ)) ≫ T.dualHomLinearEquiv hE i h₀ h R hf d g =
      T.π i ≫ g ≫ f⟦d⟧' := by
  rw [dualHomLinearEquiv, LinearEquiv.trans_apply, postcompShiftLinearEquivOfTriangEnvelope_apply]
  exact T.comp_homLinearEquiv (P := (singleton F).triangEnvelope) i _ _ R _ _

end DistinguishedFactors

end CategoryTheory.ComposableArrows
