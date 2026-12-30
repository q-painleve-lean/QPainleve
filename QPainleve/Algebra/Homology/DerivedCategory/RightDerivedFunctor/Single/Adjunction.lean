/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Projective
public import QPainleve.Algebra.Homology.Single.Projective
import TauCeti.Algebra.Homology.DerivedCategory.Functoriality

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

theorem singleHomRightDerivedFunctorEquiv_naturality_right
    (f : (singleFunctor D i).obj (L.obj P) ⟶ K) (u : K ⟶ K') :
    adj.singleHomRightDerivedFunctorEquiv R P i K' (f ≫ u) =
      adj.singleHomRightDerivedFunctorEquiv R P i K f ≫ G.rightDerivedFunctor.map u := by
  simp only [singleHomRightDerivedFunctorEquiv_apply, ← Category.assoc,
    homRightDerivedFunctorEquiv_naturality_right]

/-- The inverse comparison commutes with maps in the derived target. -/
theorem singleHomRightDerivedFunctorEquiv_symm_naturality_right
    (f : (singleFunctor C i).obj P ⟶ G.rightDerivedFunctor.obj K) (u : K ⟶ K') :
    (adj.singleHomRightDerivedFunctorEquiv R P i K').symm (f ≫ G.rightDerivedFunctor.map u) =
      (adj.singleHomRightDerivedFunctorEquiv R P i K).symm f ≫ u := by
  apply (adj.singleHomRightDerivedFunctorEquiv R P i K').injective
  rw [LinearEquiv.apply_symm_apply, singleHomRightDerivedFunctorEquiv_naturality_right,
    LinearEquiv.apply_symm_apply]

variable {P} {P' : C} [Projective P']

/-- The comparison respects precomposition by maps of projective objects. -/
theorem singleHomRightDerivedFunctorEquiv_naturality_left (v : P' ⟶ P)
    (f : (singleFunctor D i).obj (L.obj P) ⟶ K) :
    adj.singleHomRightDerivedFunctorEquiv R P' i K ((singleFunctor D i).map (L.map v) ≫ f) =
      (singleFunctor C i).map v ≫ adj.singleHomRightDerivedFunctorEquiv R P i K f := by
  have hd := (singleFunctorIsoCompQ D i).inv.naturality (L.map v)
  have hc := (singleFunctorIsoCompQ C i).hom.naturality v
  have hl := (L.mapCochainComplexSingleFunctor i).hom.naturality v
  simp only [Functor.comp_map] at hd hc hl
  rw [singleHomRightDerivedFunctorEquiv_apply, singleHomRightDerivedFunctorEquiv_apply,
    ← Category.assoc ((singleFunctor C i).map v), hc, Category.assoc _ (Q.map _),
    ← homRightDerivedFunctorEquiv_naturality_left,
    ← Category.assoc (Q.map _) (Q.map _), ← Functor.map_comp, hl, Functor.map_comp]
  simp only [Category.assoc, ← reassoc_of% hd]

/-- Inverse mates respect precomposition by maps of projective objects. -/
theorem singleHomRightDerivedFunctorEquiv_symm_naturality_left (v : P' ⟶ P)
    (f : (singleFunctor C i).obj P ⟶ G.rightDerivedFunctor.obj K) :
    (adj.singleHomRightDerivedFunctorEquiv R P' i K).symm ((singleFunctor C i).map v ≫ f) =
      (singleFunctor D i).map (L.map v) ≫
        (adj.singleHomRightDerivedFunctorEquiv R P i K).symm f := by
  apply (adj.singleHomRightDerivedFunctorEquiv R P' i K).injective
  rw [LinearEquiv.apply_symm_apply, singleHomRightDerivedFunctorEquiv_naturality_left,
    LinearEquiv.apply_symm_apply]

variable [PreservesFiniteLimits L]

/-- On projective stalks, the comparison is the derived adjunction for an exact
left adjoint, using its canonical identification on stalk complexes. -/
theorem singleHomRightDerivedFunctorEquiv_eq_homEquiv
    (f : (singleFunctor D i).obj (L.obj P) ⟶ K) :
    letI := adj.isLeftAdjoint
    adj.singleHomRightDerivedFunctorEquiv R P i K f =
      adj.mapDerivedCategoryAdjunction.homEquiv _ _
        ((L.mapDerivedCategorySingleFunctor i).hom.app P ≫ f) := by
  have := adj.isLeftAdjoint
  rw [singleHomRightDerivedFunctorEquiv_apply, homRightDerivedFunctorEquiv_eq_homEquiv]
  erw [← adj.mapDerivedCategoryAdjunction.homEquiv_naturality_left]
  rw [← Category.assoc _ _ f, ← Category.assoc _ _ f,
    ← L.mapDerivedCategory_map_comp_mapDerivedCategorySingleFunctor_hom_app P i]
  simp only [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id,
    Category.id_comp]

end CategoryTheory.Adjunction
