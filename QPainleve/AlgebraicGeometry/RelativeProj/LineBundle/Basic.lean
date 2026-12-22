/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.RelativeProj.Isomorphism
public import QPainleve.AlgebraicGeometry.RelativeProj.ProjectiveBundle
public import QPainleve.AlgebraicGeometry.RelativeProj.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying

/-!
# Relative projectivization of a line bundle

An epimorphism onto a line bundle induces a closed section of the source projective bundle, with
tautological twist given by the quotient. This is Tau Ceti's
`projectiveBundle.sectionOfQuotient`, stated for bundles of constant rank one. We describe the
section on affine charts, under isomorphisms of the source bundle and under base change.

We use the quotient convention of [Stacks, Section 27.21][stacks-01OA].

[stacks-01OA]: https://stacks.math.columbia.edu/tag/01OA
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open GradedQuasicoherentAlgebra CategoryTheory.CommMon ProjectiveBundles

variable {X : Scheme.{u}} (E : FixedRank X 1) {F : QuasicoherentSheaf X}

local notation "ℒ[" E "]" =>
  Functor.obj (FiniteLocallyFreeSheaf.toQuasicoherent _) (ObjectProperty.FullSubcategory.obj E)
local notation "𝒜[" F "]" =>
  ObjectProperty.FullSubcategory.obj (Functor.obj (gradedSymmetricAlgebra _) F)
local notation "φ[" q "]" =>
  InducedCategory.Hom.hom (CategoryTheory.Functor.map (gradedSymmetricAlgebra X) q)

/-- A bundle of constant rank one is an invertible sheaf. -/
instance isInvertible_rankOne : SheafOfModules.isInvertible X E.obj.obj :=
  FixedRank.toInvertible_obj_obj X E ▸ ((FixedRank.toInvertible X).obj E).property

/-- The structure morphism of the projectivization of a rank-one vector bundle is an
isomorphism. -/
instance isIso_relativeProjToBase_rankOne : IsIso 𝒜[ℒ[E]].relativeProjToBase :=
  projectiveBundle.isIso_projection_of_isInvertible (E := E.obj.obj)

/-- A quotient onto a line bundle gives a section of the relative projective spectrum of
the symmetric algebra, in the quotient convention. -/
def relativeProjSectionOfQuotient (q : F ⟶ ℒ[E]) [Epi q.hom] : X ⟶ 𝒜[F].relativeProj :=
  projectiveBundle.sectionOfQuotient (F := F) ⟨E.obj.obj, inferInstance⟩ q.hom

/-- The section of a line quotient is Tau Ceti's section of the projective bundle. -/
theorem relativeProjSectionOfQuotient_def (q : F ⟶ ℒ[E]) [Epi q.hom] :
    E.relativeProjSectionOfQuotient q =
      projectiveBundle.sectionOfQuotient (F := F) ⟨E.obj.obj, inferInstance⟩ q.hom :=
  (rfl)

private theorem relativeProjSectionOfQuotient_eq_mapOfEpi (q : F ⟶ ℒ[E]) [Epi q.hom] :
    E.relativeProjSectionOfQuotient q = inv 𝒜[ℒ[E]].relativeProjToBase ≫
      projectiveBundle.mapOfEpi (F := F) (G := ℒ[E]) q.hom := by
  let L : InvertibleSheaf X := ⟨E.obj.obj, inferInstance⟩
  have h : (projectiveBundle.rankOne L).inv = inv (projectiveBundle.projection X L.obj) :=
    IsIso.eq_inv_of_inv_hom_id (projectiveBundle.rankOne_inv_projection L)
  exact (projectiveBundle.sectionOfQuotient_def L q.hom).trans (congrArg (· ≫ _) h)

/-- The section of a line quotient is the inverse of the rank-one projection followed by the
map of relative projective spectra induced by the quotient. -/
theorem relativeProjSectionOfQuotient_eq (q : F ⟶ ℒ[E]) [Epi q.hom] :
    E.relativeProjSectionOfQuotient q = inv 𝒜[ℒ[E]].relativeProjToBase ≫
      relativeProjMap φ[q] (projectiveBundle.irrelevant_le_map_of_epi q.hom) :=
  (E.relativeProjSectionOfQuotient_eq_mapOfEpi q).trans
    (congrArg (_ ≫ ·) (projectiveBundle.mapOfEpi_def q.hom))

/-- The morphism defined by a line quotient is a section over the base. -/
@[reassoc (attr := simp)]
theorem relativeProjSectionOfQuotient_toBase (q : F ⟶ ℒ[E]) [Epi q.hom] :
    E.relativeProjSectionOfQuotient q ≫ 𝒜[F].relativeProjToBase = 𝟙 X :=
  projectiveBundle.sectionOfQuotient_projection (F := F) ⟨E.obj.obj, inferInstance⟩ q.hom

/-- The section defined by a line quotient is a closed immersion. -/
instance isClosedImmersion_relativeProjSectionOfQuotient (q : F ⟶ ℒ[E]) [Epi q.hom] :
    IsClosedImmersion (E.relativeProjSectionOfQuotient q) := by
  have := projectiveBundle.isClosedImmersion_mapOfEpi (F := F) (G := ℒ[E]) q.hom
  rw [relativeProjSectionOfQuotient_eq_mapOfEpi]
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance this

/-- The section associated to a line quotient pulls the tautological twist back
to the quotient line bundle. -/
def relativeProjSectionOfQuotientPullbackTwistingSheafOneIso
    (q : F ⟶ ℒ[E]) [Epi q.hom] :
    (Scheme.Modules.pullback (E.relativeProjSectionOfQuotient q)).obj
      (𝒜[F].relativeProjTwistingSheaf 1) ≅ E.obj.obj :=
  projectiveBundle.sectionOfQuotientTwistIso (F := F) ⟨E.obj.obj, inferInstance⟩ q.hom

/-- The affine projective morphism of the quotient on sections, followed by
the source chart, factors through the relative section of the line quotient. -/
@[reassoc]
theorem projSymmetricAlgebraSectionsIso_hom_comp_relativeProjSectionOfQuotient
    (q : F ⟶ ℒ[E]) [Epi q.hom] (U : X.AffineZariskiSite)
    (hq : let f := ((Scheme.Modules.sectionsFunctor U.toOpens).map q.hom).hom
      HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U.toOpens)
            ((Scheme.Modules.sectionsFunctor U.toOpens).obj E.obj.obj)) ≤
        (HomogeneousIdeal.irrelevant
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U.toOpens)
            ((Scheme.Modules.sectionsFunctor U.toOpens).obj F.obj))).map
              (SymmetricAlgebra.gradedMap Γ(X, U.toOpens) f)) :
    let p := 𝒜[ℒ[E]].relativeProjToBase
    let f := ((Scheme.Modules.sectionsFunctor U.toOpens).map q.hom).hom
    Proj.map (SymmetricAlgebra.gradedMap Γ(X, U.toOpens) f) hq ≫
        (F.projSymmetricAlgebraSectionsIso U).hom ≫ 𝒜[F].relativeProjCover.f U =
      (ℒ[E].projSymmetricAlgebraSectionsIso U).hom ≫ 𝒜[ℒ[E]].relativeProjCover.f U ≫
        p ≫ E.relativeProjSectionOfQuotient q := by
  dsimp only
  let j := (ℒ[E].projSymmetricAlgebraSectionsIso U).hom
  let c := 𝒜[F].relativeProjCover.f U
  let c' := 𝒜[ℒ[E]].relativeProjCover.f U
  let hφ := projectiveBundle.irrelevant_le_map_of_epi (F := F) (G := ℒ[E]) q.hom
  let f := relativeProjMap φ[q] hφ
  let g := (relativeProjFunctorMap φ[q] hφ).app U
  have hchart := QuasicoherentSheaf.projSymmetricAlgebraSectionsIso_hom_comp_relativeProjMap
    U q hφ hq
  have hcover : c' ≫ f = g ≫ c := relativeProjCover_f_relativeProjMap φ[q] hφ U
  calc
    _ = (j ≫ g) ≫ c := (Category.assoc ..).symm.trans (congrArg (· ≫ c) hchart.symm)
    _ = j ≫ c' ≫ f := (Category.assoc ..).trans (congrArg (j ≫ ·) hcover.symm)
    _ = _ := by simp only [relativeProjSectionOfQuotient_eq, IsIso.hom_inv_id_assoc, j, c', f]

/-- Taking a quotient section commutes with changing the source bundle by an
isomorphism. -/
@[reassoc]
theorem relativeProjSectionOfQuotient_comp_relativeProjMapIso {G : QuasicoherentSheaf X}
    (e : G ≅ F) (q : F ⟶ ℒ[E]) [Epi q.hom] :
    let : Epi (e.hom ≫ q).hom := by
      let incl : QuasicoherentSheaf X ⥤ SheafOfModules X.ringCatSheaf := ObjectProperty.ι _
      exact epi_comp' (Functor.map_isIso incl e.hom).epi_of_iso ‹Epi q.hom›
    let eAlg : 𝒜[G] ≅ 𝒜[F] :=
      (ObjectProperty.ι _).mapIso ((gradedSymmetricAlgebra X).mapIso e)
    E.relativeProjSectionOfQuotient q ≫ (relativeProjMapIso eAlg).hom =
      E.relativeProjSectionOfQuotient (e.hom ≫ q) := by
  simp only [relativeProjSectionOfQuotient_eq, relativeProjMapIso_hom, Category.assoc]
  congr 1
  simp only [Functor.mapIso_hom, ObjectProperty.ι_map, Functor.map_comp]
  exact (relativeProjMap_comp _ _ _ _ _).symm

section Pullback

variable {Y : Scheme.{u}} (f : X ⟶ Y) (E' : FixedRank Y 1) {F' : QuasicoherentSheaf Y}
  (i : F ≅ (QuasicoherentSheaf.pullback f).obj F')
  (j : ℒ[E] ≅ (QuasicoherentSheaf.pullback f).obj ℒ[E'])

/-- The section of a projectivization associated to a line quotient is carried
to the corresponding section under base change when the quotient maps
commute with the chosen pullback identifications. -/
@[reassoc]
theorem relativeProjSectionOfQuotient_comp_projectionOfPullback
    (q : F ⟶ ℒ[E]) (q' : F' ⟶ ℒ[E']) [Epi q.hom] [Epi q'.hom]
    (h : i.hom ≫ (QuasicoherentSheaf.pullback f).map q' = q ≫ j.hom) :
    E.relativeProjSectionOfQuotient q ≫
        QuasicoherentSheaf.projectivizationProjectionOfPullback f i =
      f ≫ E'.relativeProjSectionOfQuotient q' := by
  let e := QuasicoherentSheaf.projectivizationProjectionOfPullback f j
  have hbase : inv 𝒜[ℒ[E]].relativeProjToBase ≫ e =
      f ≫ inv 𝒜[ℒ[E']].relativeProjToBase := by
    apply (cancel_mono 𝒜[ℒ[E']].relativeProjToBase).mp
    simp only [e, Category.assoc, QuasicoherentSheaf.projectivizationProjectionOfPullback_toBase,
      IsIso.inv_hom_id_assoc, IsIso.inv_hom_id, Category.comp_id]
  have hq := QuasicoherentSheaf.mapOfEpi_comp_projectivizationProjectionOfPullback f i j q q' h
  rw [relativeProjSectionOfQuotient_eq_mapOfEpi, relativeProjSectionOfQuotient_eq_mapOfEpi]
  exact (Category.assoc ..).trans ((congrArg (_ ≫ ·) hq).trans ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ _) hbase).trans (Category.assoc ..))))

end Pullback

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
