/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Composition

/-! # Compatibility of the single-sheaf pullback comparison with composition -/

public section

open CategoryTheory CategoryTheory.Functor DerivedCategory HomologicalComplex
open AlgebraicGeometry.Scheme.Modules

universe u v w t

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{t} Z.Modules]

/-- On a sheaf in one degree the identity comparison is induced by ordinary pullback. -/
@[reassoc]
theorem derivedPullbackSingleHom_id (n : ℤ) (M : X.Modules) :
    (derivedPullbackSingleHom (𝟙 X) n).app M ≫
      (singleFunctor X.Modules n).map ((pullbackId X).hom.app M) =
        (derivedPullbackIdIso X).hom.app ((singleFunctor _ n).obj M) := by
  simp only [← Q_map_single_map, derivedPullbackSingleHom_app, singleFunctorIsoCompQ_hom_app,
    singleFunctorIsoCompQ_inv_app, ← Q_obj_single_obj, map_id, Category.id_comp,
    CochainComplex.derivedPullbackIdIso_hom_app, Category.assoc]
  erw [Category.id_comp, ← Q.map_comp]
  congr 2
  rw [Iso.trans_hom, NatTrans.comp_app, ← singleMapHomologicalComplex_id_hom_app]
  change _ = (NatTrans.mapHomologicalComplex (pullbackId X).hom (.up ℤ)).app
    ((single X.Modules (.up ℤ) n).obj M) ≫ _
  rw [natTransMapHomologicalComplex_app_single_obj, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id]

/-- The two comparison maps for successive pullbacks agree with the comparison
for the composite. No acyclicity is needed for this identity. -/
@[reassoc]
theorem derivedPullbackCompIso_inv_app_comp_derivedPullbackSingleHom
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (M : Z.Modules) :
    (f.derivedPullbackCompIso g).inv.app ((singleFunctor _ n).obj M) ≫
        ((f ≫ g).derivedPullbackSingleHom n).app M =
      f.derivedPullback.map ((g.derivedPullbackSingleHom n).app M) ≫
        (f.derivedPullbackSingleHom n).app ((pullback g).obj M) ≫
        (singleFunctor _ n).map ((pullbackComp f g).hom.app M) := by
  simp only [← Q_map_single_map, derivedPullbackSingleHom_app, singleFunctorIsoCompQ_hom_app,
    singleFunctorIsoCompQ_inv_app, ← Q_obj_single_obj, map_id, Category.id_comp,
    derivedPullbackCompIso_inv_app_comp_assoc, map_comp, Category.assoc]
  erw [Category.comp_id, f.derivedPullback.map_id, Category.id_comp, Category.id_comp,
    f.derivedPullbackComplexCounit.naturality_assoc ((singleMapHomologicalComplex
      (pullback g) (.up ℤ) n).hom.app M)]
  simp only [Functor.comp_map, ← Q.map_comp]
  congr 3
  erw [natTransMapHomologicalComplex_app_single_obj (pullbackComp f g).hom (.up ℤ) n M,
    Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id,
    singleMapHomologicalComplex_comp_hom_app, Category.id_comp, Category.assoc]

end AlgebraicGeometry.Scheme.Hom
