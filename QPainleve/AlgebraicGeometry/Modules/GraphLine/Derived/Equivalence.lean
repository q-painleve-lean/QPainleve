/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Equivalence
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Equivalence

/-! # Reconstruction from a derived graph line -/

public noncomputable section

open TauCeti.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) [IsSeparated f]

/-- A derived graph line of degree `n` on a separated morphism is equivalent,
including its automorphisms, to a section and a line on the base. -/
@[expose] def derivedGraphLineEquiv : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ≌
    (f.graphLineProperty.singleCore n).FullSubcategory :=
  f.graphLineEquiv.trans (f.graphLineProperty.singleCoreEquiv n).symm

@[simp] theorem derivedGraphLineEquiv_functor_obj_obj
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((f.derivedGraphLineEquiv n).functor.obj x).obj =
      (singleFunctor X.Modules n).core.obj (f.graphLine.obj x) := by
  unfold derivedGraphLineEquiv
  change (singleFunctor X.Modules n).core.obj (f.graphLineEquiv.functor.obj x).obj = _
  rw [graphLineEquiv_functor_obj_obj]

@[simp] theorem derivedGraphLineEquiv_functor_map_hom
    {x y : Discrete (SplitEpi f) × Core (InvertibleSheaf S)} (a : x ⟶ y) :
    ((f.derivedGraphLineEquiv n).functor.map a).hom =
      eqToHom (f.derivedGraphLineEquiv_functor_obj_obj n x) ≫
        (singleFunctor X.Modules n).core.map (f.graphLine.map a) ≫
        eqToHom (f.derivedGraphLineEquiv_functor_obj_obj n y).symm := by
  unfold derivedGraphLineEquiv
  change (singleFunctor X.Modules n).core.map (f.graphLineEquiv.functor.map a).hom = _
  rw [graphLineEquiv_functor_map_hom, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map]
  rfl

variable (K : (f.graphLineProperty.singleCore n).FullSubcategory)

theorem derivedGraphLineEquiv_inverse_obj :
    (f.derivedGraphLineEquiv n).inverse.obj K =
      f.graphLineEquiv.inverse.obj ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by rfl

@[simp] theorem derivedGraphLineEquiv_inverse_map
    {K L : (f.graphLineProperty.singleCore n).FullSubcategory} (a : K ⟶ L) :
    (f.derivedGraphLineEquiv n).inverse.map a =
      f.graphLineEquiv.inverse.map ((f.graphLineProperty.singleCoreEquiv n).functor.map a) := by rfl

/-- The equation of the reconstructed section is the annihilator of the
cohomology sheaf in the specified degree. -/
theorem derivedGraphLineEquiv_inverse_ker :
    ((f.derivedGraphLineEquiv n).inverse.obj K).1.as.section_.ker =
      f.graphLineIdeal ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by
  rw [derivedGraphLineEquiv_inverse_obj, graphLineEquiv_inverse_ker]

/-- Direct image of the cohomology sheaf recovers the line, naturally
in isomorphisms of complexes. -/
def derivedGraphLineEquivInverseSndIso :
    (f.derivedGraphLineEquiv n).inverse ⋙
      CategoryTheory.Prod.snd _ _ ⋙ (SheafOfModules.isInvertible S).ι.core ≅
    (f.graphLineProperty.singleCore n).ι ⋙
      (homologyFunctor X.Modules n).core ⋙ (pushforward f).core :=
  Functor.isoWhiskerLeft (f.graphLineProperty.singleCoreEquiv n).functor
    f.graphLineEquivInverseSndIso

@[simp] theorem derivedGraphLineEquivInverseSndIso_hom_app :
    (f.derivedGraphLineEquivInverseSndIso n).hom.app K =
      f.graphLineEquivInverseSndIso.hom.app
        ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by rfl

@[simp] theorem derivedGraphLineEquivInverseSndIso_inv_app :
    (f.derivedGraphLineEquivInverseSndIso n).inv.app K =
      f.graphLineEquivInverseSndIso.inv.app
        ((f.graphLineProperty.singleCoreEquiv n).functor.obj K) := by rfl

end AlgebraicGeometry.Scheme.Hom
