/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! # Left derivation of a square with exact vertical functors

Consider a square with horizontal functors `F` and `G` and exact vertical
functors `A` and `B`. If postcomposition by `B` preserves the derived functor
of `F`, the universal property gives a comparison. To test its invertibility
it suffices to find simultaneous models for the two horizontal functors.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor DerivedCategory

universe w₁ w₂ w₃ w₄

namespace CategoryTheory.Functor

variable {C D S T : Type*} [Category* C] [Category* D] [Category* S] [Category* T]
    [Abelian C] [Abelian D] [Abelian S] [Abelian T]
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    [HasDerivedCategory.{w₃} S] [HasDerivedCategory.{w₄} T]
    (A : C ⥤ S) (B : D ⥤ T) [A.Additive] [B.Additive]
    [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    [PreservesFiniteLimits B] [PreservesFiniteColimits B]
    {F : C ⥤ D} {G : S ⥤ T} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {LF : DerivedCategory C ⥤ DerivedCategory D} {LG : DerivedCategory S ⥤ DerivedCategory T}

local notation "M" F:arg => mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "W" C:arg => HomologicalComplex.quasiIso C (ComplexShape.up ℤ)

variable (e : A ⋙ G ≅ F ⋙ B)
    (α : Q ⋙ LF ⟶ M F ⋙ Q) (β : Q ⋙ LG ⟶ M G ⋙ Q)
    [(LF ⋙ B.mapDerivedCategory).IsLeftDerivedFunctor
      ((associator _ _ _).inv ≫ whiskerRight α B.mapDerivedCategory) (W C)]

private def squareCounit :
    Q ⋙ A.mapDerivedCategory ⋙ LG ⟶ (M F ⋙ Q) ⋙ B.mapDerivedCategory :=
  let q : M A ⋙ M G ≅ M F ⋙ M B := NatIso.mapHomologicalComplex e (.up ℤ)
  (associator _ _ _).inv ≫ whiskerRight A.mapDerivedCategoryFactors.hom _ ≫
    (associator _ _ _).hom ≫ whiskerLeft _ β ≫
    (associator _ _ _).inv ≫ whiskerRight q.hom Q ≫
    (associator _ _ _).hom ≫ whiskerLeft _ B.mapDerivedCategoryFactors.inv ≫
    (associator _ _ _).inv

/-- Comparison from applying the lower functor after exact transport
to transporting the value of the upper left derived functor. -/
def leftDerivedSquareComparison :
    A.mapDerivedCategory ⋙ LG ⟶ LF ⋙ B.mapDerivedCategory :=
  (LF ⋙ B.mapDerivedCategory).leftDerivedLift
    ((associator _ _ _).inv ≫ whiskerRight α B.mapDerivedCategory) (W C) _
    (squareCounit A B e β)

@[reassoc (attr := simp)]
theorem leftDerivedSquareComparison_app_comp (K : CochainComplex C ℤ) :
    (leftDerivedSquareComparison A B e α β).app (Q.obj K) ≫
      B.mapDerivedCategory.map (α.app K) =
    LG.map (A.mapDerivedCategoryFactors.hom.app K) ≫ β.app ((M A).obj K) ≫
      Q.map ((NatIso.mapHomologicalComplex e (.up ℤ)).hom.app K) ≫
      B.mapDerivedCategoryFactors.inv.app ((M F).obj K) := by
  have h := (LF ⋙ B.mapDerivedCategory).leftDerived_fac_app
    ((associator _ _ _).inv ≫ whiskerRight α B.mapDerivedCategory) (W C) _
    (squareCounit A B e β) K
  simpa only [leftDerivedSquareComparison, squareCounit, NatTrans.comp_app,
    associator_inv_app, associator_hom_app, whiskerLeft_app, whiskerRight_app,
    Category.id_comp, Category.comp_id] using h

/-- It suffices to represent every derived object by a complex on which the lower
counit and the image of the upper counit are invertible. -/
theorem isIso_leftDerivedSquareComparison
    (h : ∀ K : DerivedCategory C, ∃ P : CochainComplex C ℤ, Nonempty (Q.obj P ≅ K) ∧
      IsIso (B.mapDerivedCategory.map (α.app P)) ∧ IsIso (β.app ((M A).obj P))) :
    IsIso (leftDerivedSquareComparison A B e α β) := by
  let c := leftDerivedSquareComparison A B e α β
  have (K : DerivedCategory C) : IsIso (c.app K) := by
    obtain ⟨P, ⟨i⟩, hP, hA⟩ := h K
    rw [← NatTrans.isIso_app_iff_of_iso _ i,
      ← isIso_comp_right_iff (c.app (Q.obj P)) (B.mapDerivedCategory.map (α.app P))]
    unfold c
    rw [leftDerivedSquareComparison_app_comp]
    infer_instance
  exact NatIso.isIso_of_isIso_app c

end CategoryTheory.Functor
