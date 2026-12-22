/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map

import QPainleve.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import QPainleve.AlgebraicGeometry.Modules.GradedAlgebra.SymmetricAlgebraPullback

/-!
# Projectivization under base change

Tau Ceti's `projectiveBundle.pullbackHom` presents the projectivization of a pulled-back sheaf as a
base change. It commutes with the closed immersions induced by quotients. An identification
of a quasicoherent sheaf with the pullback of another therefore gives a Cartesian comparison
of their projectivizations, compatible with quotients in the convention of
[Stacks, Section 27.21](https://stacks.math.columbia.edu/tag/01OA).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open CategoryTheory.CommMon

universe u

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace GradedQuasicoherentAlgebra

/-- The base-change comparison of relative projective spectra is natural in the graded algebra. -/
private theorem relativeProjMap_pullback_comp_relativeProjPullbackHom
    {A B : GradedQuasicoherentAlgebra Y} (g : A ⟶ B)
    (hg : ∀ U : Y.Opens, IsAffineOpen U →
      HomogeneousIdeal.irrelevant (B.obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (A.obj.gradedSectionsGrading U)).map
          (gradedSectionsGradedHom g.hom U))
    (hg' : ∀ V : X.Opens, IsAffineOpen V →
      HomogeneousIdeal.irrelevant (((pullback f).obj B).obj.gradedSectionsGrading V) ≤
        (HomogeneousIdeal.irrelevant (((pullback f).obj A).obj.gradedSectionsGrading V)).map
          (gradedSectionsGradedHom ((pullback f).map g).hom V)) :
    relativeProjMap ((pullback f).map g).hom hg' ≫ A.relativeProjPullbackHom f =
      B.relativeProjPullbackHom f ≫ relativeProjMap g.hom hg := by
  refine B.relativeProj_pullback_hom_ext f fun V U hVU ↦ ?_
  have hV := relativeProjCover_f_relativeProjMap ((pullback f).map g).hom hg' V
  have hU := relativeProjCover_f_relativeProjMap g.hom hg U
  rw [relativeProjFunctorMap_app] at hV hU
  have hA := A.relativeProjCover_f_relativeProjPullbackHom f V U hVU
  have hB := B.relativeProjCover_f_relativeProjPullbackHom f V U hVU
  have hcomm := (Proj.map_comp _ _ (A.irrelevant_le_map_pullbackGradedSectionsGradedHom f hVU
      U.property V.property) (hg' V.toOpens V.property)).symm.trans
    ((Proj.map_congr (pullbackGradedSectionsGradedHom_naturality f g hVU) _ _).trans
      (Proj.map_comp _ _ (hg U.toOpens U.property)
        (B.irrelevant_le_map_pullbackGradedSectionsGradedHom f hVU U.property V.property)))
  exact ((Category.assoc ..).symm.trans (congrArg (· ≫ A.relativeProjPullbackHom f) hV)).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) hA).trans ((Category.assoc ..).symm.trans
    ((congrArg (· ≫ A.obj.relativeProjCover.f U) hcomm).trans ((Category.assoc ..).trans
      ((congrArg (_ ≫ ·) hU).symm.trans ((Category.assoc ..).symm.trans
        ((congrArg (· ≫ relativeProjMap g.hom hg) hB).symm.trans (Category.assoc ..)))))))))

end GradedQuasicoherentAlgebra

namespace QuasicoherentSheaf

local notation "A[" E "]" => Functor.obj (gradedSymmetricAlgebra _) E

variable {E E' : QuasicoherentSheaf X} {F F' : QuasicoherentSheaf Y}

/-- The base-change comparison of projective bundles commutes with the maps induced by a
quotient and its pullback. -/
@[reassoc]
theorem mapOfEpi_pullback_comp_pullbackHom (q : F ⟶ F') [Epi q.hom]
    [Epi ((pullback f).map q).hom] :
    projectiveBundle.mapOfEpi ((pullback f).map q).hom ≫ projectiveBundle.pullbackHom f F =
      projectiveBundle.pullbackHom f F' ≫ projectiveBundle.mapOfEpi q.hom := by
  let ι := ObjectProperty.ι (isGradedQuasicoherentAlgebra X)
  let s (G : QuasicoherentSheaf Y) :
      ((GradedQuasicoherentAlgebra.pullback f).obj A[G]).obj ≅ A[(pullback f).obj G].obj :=
    ι.mapIso (pullbackGradedSymmetricAlgebraIso f G)
  let g := (gradedSymmetricAlgebra Y).map q
  let g' := (gradedSymmetricAlgebra X).map ((pullback f).map q)
  let p := (GradedQuasicoherentAlgebra.pullback f).map g
  have hs (G : QuasicoherentSheaf Y) (U : X.Opens) (_ : IsAffineOpen U) :=
    irrelevant_le_map_of_isIso (s G).hom U
  have hg := projectiveBundle.irrelevant_le_map_of_epi q.hom
  have hg' := projectiveBundle.irrelevant_le_map_of_epi ((pullback f).map q).hom
  have hc : (pullbackGradedSymmetricAlgebraIso f F).hom ≫ g' =
      p ≫ (pullbackGradedSymmetricAlgebraIso f F').hom := by
    have h := (pullbackGradedSymmetricAlgebraNatIso f).hom.naturality q
    simp only [Functor.comp_map, ← Iso.app_hom, pullbackGradedSymmetricAlgebraNatIso_app,
      Iso.symm_hom] at h
    rw [Iso.comp_inv_eq, Category.assoc] at h
    exact (Iso.eq_inv_comp _).mp h
  have hc' : (s F).hom ≫ g'.hom = p.hom ≫ (s F').hom := congrArg ι.map hc
  have hgs (U : X.Opens) (hU : IsAffineOpen U) :
      HomogeneousIdeal.irrelevant (A[(pullback f).obj F'].obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback f).obj
          A[F]).obj.gradedSectionsGrading U)).map
            (gradedSectionsGradedHom ((s F).hom ≫ g'.hom) U) := by
    rw [gradedSectionsGradedHom_comp]
    exact HomogeneousIdeal.irrelevant_le_map_comp (hs F U hU) (hg' U hU)
  have hp (U : X.Opens) (hU : IsAffineOpen U) :
      HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback f).obj
          A[F']).obj.gradedSectionsGrading U) ≤
        (HomogeneousIdeal.irrelevant (((GradedQuasicoherentAlgebra.pullback f).obj
          A[F]).obj.gradedSectionsGrading U)).map (gradedSectionsGradedHom p.hom U) := by
    have h : p.hom = ((s F).hom ≫ g'.hom) ≫ (s F').inv := by
      rw [hc', Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h, gradedSectionsGradedHom_comp]
    exact HomogeneousIdeal.irrelevant_le_map_comp (hgs U hU)
      (irrelevant_le_map_of_isIso (s F').inv U)
  rw [projectiveBundle.pullbackHom_def, projectiveBundle.pullbackHom_def,
    projectiveBundle.relativeProjPullbackIso_hom, projectiveBundle.relativeProjPullbackIso_hom,
    projectiveBundle.mapOfEpi_def, projectiveBundle.mapOfEpi_def]
  have h₁ := (relativeProjMap_comp (s F).hom g'.hom (hs F) hg' hgs).symm.trans
    ((relativeProjMap_congr hc' hgs (hc' ▸ hgs)).trans
      (relativeProjMap_comp p.hom (s F').hom hp (hs F') (hc' ▸ hgs)))
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc ..).trans
    ((congrArg (_ ≫ ·)
      (GradedQuasicoherentAlgebra.relativeProjMap_pullback_comp_relativeProjPullbackHom f g hg
        hp)).trans (Category.assoc ..).symm)))

private abbrev homIso (i : E ≅ (pullback f).obj F) : ((pullback f).obj F).obj ≅ E.obj :=
  (ObjectProperty.ι _).mapIso i.symm

/-- The projection from the projectivization of a sheaf identified with a pullback
to the projectivization of the original sheaf. -/
def projectivizationProjectionOfPullback (i : E ≅ (pullback f).obj F) :
    A[E].obj.relativeProj ⟶ A[F].obj.relativeProj :=
  projectiveBundle.mapOfEpi (F := (pullback f).obj F) (G := E) (homIso f i).hom ≫
    projectiveBundle.pullbackHom f F

/-- The projection is a Cartesian comparison over the chosen map of bases. -/
theorem isPullback_projectivizationProjectionOfPullback (i : E ≅ (pullback f).obj F) :
    IsPullback A[E].obj.relativeProjToBase (projectivizationProjectionOfPullback f i)
      f A[F].obj.relativeProjToBase := by
  have h : IsPullback (projectiveBundle.mapOfEpi (F := (pullback f).obj F) (G := E)
      (homIso f i).hom) (projectiveBundle.projection X E.obj)
      (projectiveBundle.projection X ((pullback f).obj F).obj) (𝟙 X) :=
    .of_horiz_isIso ⟨by simp⟩
  have h' := (h.paste_horiz (projectiveBundle.isPullback f F).flip).flip
  rwa [Category.id_comp] at h'

/-- The projection commutes with the projective bundle structure maps. -/
@[reassoc (attr := simp)]
theorem projectivizationProjectionOfPullback_toBase (i : E ≅ (pullback f).obj F) :
    projectivizationProjectionOfPullback f i ≫ A[F].obj.relativeProjToBase =
      A[E].obj.relativeProjToBase ≫ f :=
  (isPullback_projectivizationProjectionOfPullback f i).w.symm

/-- The identity identification gives Tau Ceti's base-change projection. -/
theorem projectivizationProjectionOfPullback_refl :
    projectivizationProjectionOfPullback f (Iso.refl ((pullback f).obj F)) =
      projectiveBundle.pullbackHom f F :=
  (congrArg (· ≫ _) (projectiveBundle.mapOfEpi_id ((pullback f).obj F))).trans
    (Category.id_comp _)

/-- Compatible pullback identifications of generators preserve the maps on
projectivizations induced by quotients. -/
@[reassoc]
theorem mapOfEpi_comp_projectivizationProjectionOfPullback
    (i : E ≅ (pullback f).obj F) (i' : E' ≅ (pullback f).obj F')
    (q : E ⟶ E') (q' : F ⟶ F') [Epi q.hom] [Epi q'.hom]
    (hc : i.hom ≫ (pullback f).map q' = q ≫ i'.hom) :
    projectiveBundle.mapOfEpi q.hom ≫ projectivizationProjectionOfPullback f i =
      projectivizationProjectionOfPullback f i' ≫ projectiveBundle.mapOfEpi q'.hom := by
  have h : (homIso f i).hom ≫ q.hom = ((pullback f).map q').hom ≫ (homIso f i').hom :=
    congrArg (ObjectProperty.ι _).map ((Iso.inv_comp_eq i).mpr (by
      rw [← Category.assoc, hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]) :
        i.inv ≫ q = (pullback f).map q' ≫ i'.inv)
  have h' : (homIso f i).hom ≫ q.hom ≫ (homIso f i').inv = ((pullback f).map q').hom := by
    rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : Epi ((pullback f).map q').hom := h' ▸ inferInstance
  have hm : projectiveBundle.mapOfEpi q.hom ≫
      projectiveBundle.mapOfEpi (F := (pullback f).obj F) (G := E) (homIso f i).hom =
        projectiveBundle.mapOfEpi (F := (pullback f).obj F') (G := E') (homIso f i').hom ≫
          projectiveBundle.mapOfEpi ((pullback f).map q').hom := by
    simp only [← projectiveBundle.mapOfEpi_comp, h]
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ projectiveBundle.pullbackHom f F) hm).trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (mapOfEpi_pullback_comp_pullbackHom f q')).trans
      (Category.assoc ..).symm)))

/-- Projectivizing a quasicoherent sheaf identified with a pullback along a
base isomorphism gives an isomorphism of the projective spectra. -/
def projectivizationIsoOfPullback (e : X ≅ Y) (i : E ≅ (pullback e.hom).obj F) :
    A[E].obj.relativeProj ≅ A[F].obj.relativeProj := by
  letI := (isPullback_projectivizationProjectionOfPullback e.hom i).isIso_snd_of_isIso
  exact asIso (projectivizationProjectionOfPullback e.hom i)

/-- The projectivization comparison covers the given base isomorphism. -/
@[reassoc (attr := simp)]
theorem projectivizationIsoOfPullback_hom_toBase (e : X ≅ Y) (i : E ≅ (pullback e.hom).obj F) :
    (projectivizationIsoOfPullback e i).hom ≫ A[F].obj.relativeProjToBase =
      A[E].obj.relativeProjToBase ≫ e.hom :=
  projectivizationProjectionOfPullback_toBase e.hom i

/-- The isomorphism over a base isomorphism has the Cartesian projection as its
forward morphism. -/
theorem projectivizationIsoOfPullback_hom (e : X ≅ Y) (i : E ≅ (pullback e.hom).obj F) :
    (projectivizationIsoOfPullback e i).hom = projectivizationProjectionOfPullback e.hom i :=
  (rfl)

end QuasicoherentSheaf

end TauCeti.AlgebraicGeometry
