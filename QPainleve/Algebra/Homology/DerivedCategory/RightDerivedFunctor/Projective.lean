/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Linear
public import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic

/-! # Right derived adjunction on K-projective sources -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open TauCeti DerivedCategory

namespace CategoryTheory.Adjunction

variable (R : Type*) [Ring R]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
    {L : C ⥤ D} {G : D ⥤ C} [L.Additive] [G.Additive] [G.Linear R]
    (adj : L ⊣ G) (P : CochainComplex C ℤ) [P.IsKProjective]

/-- The right derived adjunction on a K-projective source. Only the target
category needs K-injective resolutions, and the left adjoint need not be exact. -/
def homRightDerivedFunctorEquiv (K : DerivedCategory D) :
    (Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P) ⟶ K) ≃ₗ[R]
      (Q.obj P ⟶ G.rightDerivedFunctor.obj K) :=
  let p := (HomotopyCategory.quotient C (.up ℤ)).obj P
  let l := L.mapHomotopyCategory (.up ℤ)
  let e := (Qh.mapIso ((L.mapHomotopyCategoryFactors (.up ℤ)).app P)) ≪≫
    (quotientCompQhIso D).app _
  (Linear.homCongr R e.symm (Iso.refl K)).trans <|
    ((kInjectiveReplacementAdjunction D).homLinearEquiv R (l.obj p) K).trans <|
    ((adj.mapHomotopyCategory (.up ℤ)).homLinearEquiv R p
      ((kInjectiveReplacement D).obj K)).trans <|
    (LinearEquiv.ofBijective (Qh.mapLinearMap R)
      (CochainComplex.IsKProjective.Qh_map_bijective P _)).trans <|
    Linear.homCongr R ((quotientCompQhIso C).app P)
      (G.rightDerivedFunctorIsoKInjectiveReplacement.symm.app K)

variable {K K' : DerivedCategory D}

/-- Compute the mate by applying the two homotopy-category adjunctions
before localizing the result. -/
theorem homRightDerivedFunctorEquiv_apply
    (f : Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P) ⟶ K) :
    adj.homRightDerivedFunctorEquiv R P K f =
      (quotientCompQhIso C).inv.app P ≫
        Qh.map ((adj.mapHomotopyCategory (.up ℤ)).homEquiv _ _
          ((kInjectiveReplacementAdjunction D).homEquiv _ _
            ((Qh.map ((L.mapHomotopyCategoryFactors (.up ℤ)).hom.app P) ≫
              (quotientCompQhIso D).hom.app _) ≫ f))) ≫
        G.rightDerivedFunctorIsoKInjectiveReplacement.inv.app K := by
  simp only [homRightDerivedFunctorEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id, homLinearEquiv_apply]
  rw [Category.assoc]
  rfl

/-- Naturality in the derived target. -/
theorem homRightDerivedFunctorEquiv_naturality_right
    (f : Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P) ⟶ K) (u : K ⟶ K') :
    adj.homRightDerivedFunctorEquiv R P K' (f ≫ u) =
      adj.homRightDerivedFunctorEquiv R P K f ≫ G.rightDerivedFunctor.map u := by
  have h := G.rightDerivedFunctorIsoKInjectiveReplacement.inv.naturality u
  simp only [Functor.comp_map] at h
  simp only [homRightDerivedFunctorEquiv_apply, ← Category.assoc, homEquiv_naturality_right,
    Functor.map_comp]
  simp only [Category.assoc, h]

/-- The inverse comparison commutes with maps in the derived target. -/
theorem homRightDerivedFunctorEquiv_symm_naturality_right
    (f : Q.obj P ⟶ G.rightDerivedFunctor.obj K) (u : K ⟶ K') :
    (adj.homRightDerivedFunctorEquiv R P K').symm (f ≫ G.rightDerivedFunctor.map u) =
      (adj.homRightDerivedFunctorEquiv R P K).symm f ≫ u := by
  apply (adj.homRightDerivedFunctorEquiv R P K').injective
  rw [LinearEquiv.apply_symm_apply, homRightDerivedFunctorEquiv_naturality_right,
    LinearEquiv.apply_symm_apply]

variable {P} {P' : CochainComplex C ℤ} [P'.IsKProjective]

/-- Precomposition by a chain map corresponds to precomposition by its image. -/
theorem homRightDerivedFunctorEquiv_naturality_left (v : P' ⟶ P)
    (f : Q.obj ((L.mapHomologicalComplex (.up ℤ)).obj P) ⟶ K) :
    adj.homRightDerivedFunctorEquiv R P' K
        (Q.map ((L.mapHomologicalComplex (.up ℤ)).map v) ≫ f) =
      Q.map v ≫ adj.homRightDerivedFunctorEquiv R P K f := by
  have hd := (quotientCompQhIso D).hom.naturality ((L.mapHomologicalComplex (.up ℤ)).map v)
  have hc := (quotientCompQhIso C).inv.naturality v
  have hl := (L.mapHomotopyCategoryFactors (.up ℤ)).hom.naturality v
  simp only [Functor.comp_map] at hd hc hl
  rw [homRightDerivedFunctorEquiv_apply, homRightDerivedFunctorEquiv_apply,
    ← Category.assoc (Q.map v), hc, Category.assoc _ (Qh.map _), ← Functor.map_comp_assoc,
    ← homEquiv_naturality_left, ← homEquiv_naturality_left,
    Category.assoc _ _ f, ← Category.assoc (Qh.map _) (Qh.map _),
    ← Functor.map_comp, hl, Functor.map_comp]
  simp only [Category.assoc, ← reassoc_of% hd]

/-- Inverse mates commute with precomposition by maps of K-projective complexes. -/
theorem homRightDerivedFunctorEquiv_symm_naturality_left (v : P' ⟶ P)
    (f : Q.obj P ⟶ G.rightDerivedFunctor.obj K) :
    (adj.homRightDerivedFunctorEquiv R P' K).symm (Q.map v ≫ f) =
      Q.map ((L.mapHomologicalComplex (.up ℤ)).map v) ≫
        (adj.homRightDerivedFunctorEquiv R P K).symm f := by
  apply (adj.homRightDerivedFunctorEquiv R P' K).injective
  rw [LinearEquiv.apply_symm_apply, homRightDerivedFunctorEquiv_naturality_left,
    LinearEquiv.apply_symm_apply]

end CategoryTheory.Adjunction
