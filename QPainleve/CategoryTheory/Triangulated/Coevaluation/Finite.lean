/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Generators.Finite
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Extension.Triangle

/-! # Finiteness of graded maps from a coevaluation triangle -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {E : C}
    {k : Type*} [CommSemiring k] [Linear k C]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))

variable {X : C} {T : Triangle C} (e : T.obj₂ ≅ X)
    (hT : (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) T)
    (n : ℤ)

include ho e hT in
/-- Only finitely many shifts receive maps from the middle term. -/
theorem finite_support_of_coevaluation :
    Set.Finite {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)} := by
  have hj := (extensionTriangles_iff _ _ _).mp hT
  refine (finite_support_hom_shift_of_triangEnvelopeIter_zero_singleton ho hj.2.2).subset
    fun n hn ↦ ?_
  let a := Equiv.ofBijective _
    ((leftOrthogonal_obj₁_iff_bijective_precomp hj.1 E).mp hj.2.1 n)
  exact (a.trans e.homFromEquiv).nontrivial_congr.mpr hn

include ho e hT in
/-- Coevaluation with values in the additive closure forces finiteness
of every graded component. -/
theorem finite_hom_of_coevaluation (h : Module.Finite k (E⟦n⟧ ⟶ E⟦n⟧)) :
    Module.Finite k (X ⟶ E⟦n⟧) := by
  have hj := (extensionTriangles_iff _ _ _).mp hT
  have hy := finite_hom_of_triangEnvelopeIter_zero_singleton ho h hj.2.2
  let a := LinearEquiv.ofBijective (Linear.leftComp k _ T.mor₂)
    ((leftOrthogonal_obj₁_iff_bijective_precomp hj.1 E).mp hj.2.1 n)
  let b := Linear.homCongr k e (Iso.refl (E⟦n⟧))
  exact (Module.Finite.equiv_iff (a.trans b)).mp hy

end CategoryTheory.ObjectProperty
