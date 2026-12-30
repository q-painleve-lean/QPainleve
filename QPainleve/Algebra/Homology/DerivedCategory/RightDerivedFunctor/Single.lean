/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Projective

/-! # Right derived adjunction on projective stalk complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open TauCeti DerivedCategory

namespace CategoryTheory.Adjunction

variable (R : Type*) [Ring R]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
    {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive] [G.Linear R]
    (adj : L ⊣ G) (P : C) [Projective P] (i : ℤ)

instance _root_.CochainComplex.isKProjective_singleFunctor_obj :
    ((CochainComplex.singleFunctor C i).obj P).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ i

/-- Right derived adjunction from the single complex on a projective object. -/
def singleHomRightDerivedFunctorEquiv (K : DerivedCategory D) :
    ((singleFunctor D i).obj (L.obj P) ⟶ K) ≃ₗ[R]
      ((singleFunctor C i).obj P ⟶ G.rightDerivedFunctor.obj K) :=
  let e := Q.mapIso ((L.mapCochainComplexSingleFunctor i).app P) ≪≫
    (singleFunctorIsoCompQ D i).symm.app (L.obj P)
  (Linear.homCongr R e.symm (Iso.refl K)).trans <|
    (adj.homRightDerivedFunctorEquiv R ((CochainComplex.singleFunctor C i).obj P) K).trans
      (Linear.homCongr R ((singleFunctorIsoCompQ C i).symm.app P) (Iso.refl _))

variable {K K' : DerivedCategory D}

theorem singleHomRightDerivedFunctorEquiv_apply (f : (singleFunctor D i).obj (L.obj P) ⟶ K) :
    adj.singleHomRightDerivedFunctorEquiv R P i K f =
      (singleFunctorIsoCompQ C i).hom.app P ≫
        adj.homRightDerivedFunctorEquiv R ((CochainComplex.singleFunctor C i).obj P) K
          (Q.map ((L.mapCochainComplexSingleFunctor i).hom.app P) ≫
            (singleFunctorIsoCompQ D i).inv.app (L.obj P) ≫ f) := by
  simp [singleHomRightDerivedFunctorEquiv, Linear.homCongr_apply]

theorem singleHomRightDerivedFunctorEquiv_naturality
    (f : (singleFunctor D i).obj (L.obj P) ⟶ K) (u : K ⟶ K') :
    adj.singleHomRightDerivedFunctorEquiv R P i K' (f ≫ u) =
      adj.singleHomRightDerivedFunctorEquiv R P i K f ≫ G.rightDerivedFunctor.map u := by
  simp only [singleHomRightDerivedFunctorEquiv_apply, ← Category.assoc,
    homRightDerivedFunctorEquiv_naturality]

end CategoryTheory.Adjunction
