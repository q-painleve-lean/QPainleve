/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Factors
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Postcomposition
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator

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
    (i : Fin n) {E F : C} (hE : (singleton E).triangEnvelope (T.obj i))
    (h₀ : ∀ d : ℤ, Subsingleton (M.left ⟶ F⟦d⟧))
    (h : ∀ j, j ≠ i → (singleton F).triangEnvelope.leftOrthogonal (T.obj j))

variable (R : Type*) [Semiring R] [Linear R C] {f : E ⟶ F}
    (hf : ∀ d : ℤ, Function.Bijective (fun g : E ⟶ E⟦d⟧ ↦ g ≫ f⟦d⟧'))

/-- Postcomposition with the test map on a single factor, followed by
extension through the filtration, computes the test on the whole object. -/
def dualHomLinearEquiv (d : ℤ) :
    (T.obj i ⟶ E⟦d⟧) ≃ₗ[R] (M.right ⟶ F⟦d⟧) :=
  (postcompShiftLinearEquivOfTriangEnvelope R (P := singleton E)
    (by rintro _ ⟨⟩; exact hf) hE d).trans
    (T.homLinearEquiv i (leftOrthogonal_of_subsingleton h₀) h R
      ((singleton F).triangEnvelope.le_shift d _ ((singleton F).le_triangEnvelope _ (by simp))))

@[reassoc (attr := simp)]
theorem comp_dualHomLinearEquiv (d : ℤ) (g : T.obj i ⟶ E⟦d⟧) :
    M.map (homOfLE (Fin.le_last i.succ)) ≫ T.dualHomLinearEquiv i hE h₀ h R hf d g =
      T.π i ≫ g ≫ f⟦d⟧' := by
  rw [dualHomLinearEquiv, LinearEquiv.trans_apply, postcompShiftLinearEquivOfTriangEnvelope_apply]
  exact T.comp_homLinearEquiv (P := (singleton F).triangEnvelope) i _ _ R _ _

end DistinguishedFactors

end CategoryTheory.ComposableArrows
