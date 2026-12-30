/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Basic
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Isomorphism

/-! # The restriction unit for an affine open immersion -/

public section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {U X : Scheme.{u}} [HasDerivedCategory.{v} U.Modules] [HasDerivedCategory.{v'} X.Modules]
    (j : U ⟶ X) [IsOpenImmersion j] [IsAffineHom j]

/-- For an affine open immersion, the derived restriction unit of a complex whose
restriction has quasi-coherent cohomology is invertible exactly when the restriction unit of each
cohomology sheaf is invertible. -/
theorem isIso_derivedRestrictAdjunction_unit_app_iff
    {K : DerivedCategory X.Modules} (hK : DQCoh U (j.derivedRestrict.obj K)) :
    IsIso (j.derivedRestrictAdjunction.unit.app K) ↔
      ∀ n : ℤ, IsIso ((restrictAdjunction j).unit.app ((homologyFunctor X.Modules n).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  refine forall_congr' fun n ↦ ?_
  let η := j.derivedRestrictAdjunction.unit.app K
  let f := (homologyFunctor X.Modules n).map η
  obtain ⟨e⟩ := j.nonempty_homology_totalDirectImage_iso hK n
  have : IsIso ((restrictAdjunction j).unit.app
      ((homologyFunctor X.Modules n).obj (j.totalDirectImage.obj (j.derivedRestrict.obj K)))) :=
    (restrictAdjunction j).isIso_unit_app_of_iso e
  have : IsIso ((Scheme.Modules.restrictFunctor j).map f) :=
    ((Scheme.Modules.restrictFunctor j).isIso_mapDerivedCategory_map_iff η).mp
      (show IsIso (j.derivedRestrict.map η) by infer_instance) n
  simpa only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    isIso_comp_right_iff] using
    (congrArg IsIso ((restrictAdjunction j).unit.naturality f)).to_iff

end AlgebraicGeometry.Scheme.Hom
