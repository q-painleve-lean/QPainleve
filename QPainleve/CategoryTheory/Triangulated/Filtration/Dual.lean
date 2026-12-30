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

variable {m : ℕ} {N : ComposableArrows C m}
    (U : N.DistinguishedFactors) (j : Fin m)
    (hE' : (singleton E).triangEnvelope (U.obj j))
    (h₀' : ∀ t : ℤ, Subsingleton (N.left ⟶ F⟦t⟧))
    (h' : ∀ l, l ≠ j → (singleton F).triangEnvelope.leftOrthogonal (U.obj l))
    {a : M.obj i.succ ⟶ N.obj j.succ} {b : M.right ⟶ N.right} {c : T.obj i ⟶ U.obj j}
    (hb : M.map (homOfLE (Fin.le_last i.succ)) ≫ b =
      a ≫ N.map (homOfLE (Fin.le_last j.succ)))
    (hc : T.π i ≫ c = a ≫ U.π j)

include hb hc in
/-- The extension of a map from the selected factor commutes with any compatible
pair of squares at the selected and final stages. The two filtrations can have
different lengths. -/
theorem dualHomLinearEquiv_naturality (t : ℤ) (g : U.obj j ⟶ E⟦t⟧) :
    T.dualHomLinearEquiv i hE h₀ h R hf t (c ≫ g) =
      b ≫ U.dualHomLinearEquiv j hE' h₀' h' R hf t g := by
  apply (T.isLocal_succ_to_last (P := (singleton F).triangEnvelope) i
    (fun l hl ↦ h l hl.ne') _ ((singleton F).triangEnvelope.le_shift t F
      ((singleton F).le_triangEnvelope _ (by simp)))).injective
  change M.map (homOfLE (Fin.le_last i.succ)) ≫ _ =
    M.map (homOfLE (Fin.le_last i.succ)) ≫ b ≫ _
  rw [comp_dualHomLinearEquiv, ← Category.assoc _ b, hb, Category.assoc a,
    comp_dualHomLinearEquiv, Category.assoc c, ← Category.assoc _ c, hc]
  simp only [Category.assoc]

end DistinguishedFactors

end CategoryTheory.ComposableArrows
