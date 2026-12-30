/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Adjunction
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition
import QPainleve.AlgebraicGeometry.Modules.Pullback.Identity
import all TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
import all TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic

/-! # Total direct image along composites of scheme morphisms -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v w t

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]
    (f : X ⟶ Y) (g : Y ⟶ Z)

local notation "G" f:arg => mapHomologicalComplex (Scheme.Modules.pushforward f) (ComplexShape.up ℤ)
local notation "R" f:arg => rightDerivedFunctorUnit (Scheme.Modules.pushforward f)
local notation "D" f:arg g:arg =>
  mapHomologicalComplexCompIso (pushforwardComp f g) (ComplexShape.up ℤ)
local notation "A" f:arg => pullbackPushforwardAdjunction f

/-- Transport total direct image along an equality of scheme morphisms. -/
def _root_.Eq.totalDirectImageCongr {f g : X ⟶ Y} (e : f = g) :
    f.totalDirectImage ≅ g.totalDirectImage :=
  eqToIso (congrArg (fun p : X ⟶ Y ↦ p.totalDirectImage) e)

@[simp]
theorem totalDirectImageCongr_refl (f : X ⟶ Y) :
    Eq.totalDirectImageCongr (rfl : f = f) = Iso.refl _ := by
  simp [Eq.totalDirectImageCongr]

/-- On a complex, transport of total direct images agrees with termwise
transport through the canonical maps into the derived functors. -/
@[reassoc (attr := simp)]
theorem _root_.Eq.totalDirectImageCongr_hom_app_fac {f g : X ⟶ Y} (e : f = g)
    (K : CochainComplex X.Modules ℤ) :
    (R f).app K ≫ e.totalDirectImageCongr.hom.app (Q.obj K) =
      Q.map ((NatIso.mapHomologicalComplex (pushforwardCongr e) (.up ℤ)).hom.app K) ≫
        (R g).app K := by
  subst e
  simp [NatIso.mapHomologicalComplex]

/-- The comparison from the total direct image along a composite to the iterated
total direct image, obtained by adjunction from composition of derived pullbacks. -/
def totalDirectImageCompIso :
    (f ≫ g).totalDirectImage ≅ f.totalDirectImage ⋙ g.totalDirectImage :=
  conjugateIsoEquiv (f ≫ g).derivedPullbackAdj
    (g.derivedPullbackAdj.comp f.derivedPullbackAdj) (derivedPullbackComp f g)

/-- Composition of total direct images is the mate of pullback composition. -/
@[simp]
theorem conjugateEquiv_derivedPullbackComp_hom :
    conjugateEquiv (f ≫ g).derivedPullbackAdj
        (g.derivedPullbackAdj.comp f.derivedPullbackAdj) (derivedPullbackComp f g).hom =
      (totalDirectImageCompIso f g).hom := by
  simp [totalDirectImageCompIso]

/-- On complex models the comparison is induced by ordinary composition
and the two maps from termwise images into total direct images. -/
@[reassoc (attr := simp)]
theorem totalDirectImageCompIso_hom_app_fac (K : CochainComplex X.Modules ℤ) :
    (R (f ≫ g)).app K ≫ (totalDirectImageCompIso f g).hom.app (Q.obj K) =
      Q.map ((D f g).inv.app K) ≫ (R g).app ((G f).obj K) ≫
        g.totalDirectImage.map ((R f).app K) := by
  apply ((g.derivedPullbackAdj.comp f.derivedPullbackAdj).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, map_comp, Category.assoc]
  erw [← conjugateEquiv_derivedPullbackComp_hom, conjugateEquiv_counit,
    (derivedPullbackComp f g).hom.naturality_assoc, map_comp_derivedPullbackAdj_counit_app,
    derivedPullbackComp_hom_app_comp_assoc]
  simp only [Functor.comp_map, Adjunction.comp_counit_app]
  have h := g.derivedPullbackAdj.counit.naturality ((R f).app K)
  simp only [Functor.comp_map, Functor.id_map] at h
  erw [← f.derivedPullback.map_comp_assoc, ← f.derivedPullback.map_comp_assoc,
    ← f.derivedPullback.map_comp_assoc, Category.assoc, Category.assoc, h,
    map_comp_derivedPullbackAdj_counit_app_assoc]
  erw [g.derivedPullbackCounit.naturality_assoc ((D f g).inv.app K)]
  simp only [map_comp, Category.assoc, Functor.comp_map, map_comp_derivedPullbackAdj_counit_app]
  erw [f.derivedPullbackCounit.naturality_assoc, f.derivedPullbackCounit.naturality_assoc]
  simp only [Functor.comp_map, ← Q.map_comp]
  congr 3
  ext n : 1
  have hc := conjugateEquiv_counit (A (f ≫ g)) ((A g).comp (A f))
    (pullbackComp f g).hom (K.X n)
  rw [conjugateEquiv_pullbackComp_hom] at hc
  simpa only [HomologicalComplex.comp_f, mapHomologicalComplexCompIso_hom_app_f,
    Adjunction.mapHomologicalComplex_counit_app_f, Functor.mapHomologicalComplex_map_f,
    mapHomologicalComplexCompIso_inv_app_f, Adjunction.comp_counit_app, Functor.comp_map]
    using! hc.symm

local notation "J" X:arg => NatIso.mapHomologicalComplex (pushforwardId X) (ComplexShape.up ℤ) ≪≫
  mapHomologicalComplexIdIso (Scheme.Modules X) (ComplexShape.up ℤ)

/-- The identification for the identity recovers ordinary identity pushforward
after the map from the termwise image. -/
@[reassoc (attr := simp)]
theorem _root_.CochainComplex.totalDirectImageIdIso_hom_app_fac
    (K : CochainComplex X.Modules ℤ) :
    (R (𝟙 X)).app K ≫ (totalDirectImageIdIso X).hom.app (Q.obj K) =
      Q.map ((J X).hom.app K) := by
  simp [totalDirectImageIdIso, rightDerivedFunctorIdIso, mapDerivedCategoryIdIso_hom_app]

/-- The two canonical identity comparisons are mates. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.conjugateEquiv_derivedPullbackId_hom
    (X : Scheme.{u}) [HasDerivedCategory.{v} X.Modules] :
    conjugateEquiv Adjunction.id (derivedPullbackAdj (𝟙 X)) X.derivedPullbackId.hom =
      (totalDirectImageIdIso X).inv := by
  rw [← cancel_epi (totalDirectImageIdIso X).hom, Iso.hom_inv_id]
  apply rightDerived_ext _ (R (𝟙 X)) (HomologicalComplex.quasiIso X.Modules (.up ℤ))
  ext K
  simp only [NatTrans.comp_app, whiskerLeft_app, NatTrans.id_app,
    CochainComplex.totalDirectImageIdIso_hom_app_fac_assoc]
  erw [Category.comp_id ((R (𝟙 X)).app K)]
  apply ((derivedPullbackAdj (𝟙 X)).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, map_comp, Category.assoc]
  erw [conjugateEquiv_counit, Adjunction.id_counit, NatTrans.id_app,
    Category.comp_id (X.derivedPullbackId.hom.app _),
    map_comp_derivedPullbackAdj_counit_app,
    X.derivedPullbackId.hom.naturality (Q.map ((J X).hom.app K))]
  let L := (G (𝟙 X)).obj K
  let i := NatIso.mapHomologicalComplex (pullbackId X) (ComplexShape.up ℤ) ≪≫
    mapHomologicalComplexIdIso X.Modules (ComplexShape.up ℤ)
  change X.derivedPullbackId.hom.app (Q.obj L) ≫ Q.map ((J X).hom.app K) = _
  rw [CochainComplex.derivedPullbackId_hom_app, Category.assoc, ← Q.map_comp]
  suffices i.hom.app L ≫ (J X).hom.app K =
      ((A (𝟙 X)).mapHomologicalComplex (.up ℤ)).counit.app K by rw [← this]
  ext n : 1
  simpa only [i, L, Iso.trans_hom, NatTrans.comp_app, HomologicalComplex.comp_f,
    NatIso.mapHomologicalComplex_hom_app_f, mapHomologicalComplexIdIso_hom_app_f,
    Category.comp_id, Adjunction.mapHomologicalComplex_counit_app_f] using!
    pullbackId_comp_pushforwardId (K.X n)

end AlgebraicGeometry.Scheme.Hom
