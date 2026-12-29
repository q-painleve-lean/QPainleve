/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Basic
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Section
import QPainleve.AlgebraicGeometry.Modules.Restriction.Section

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

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
  (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))

local notation "U" => (L.obj.nonvanishingLocus s)

/-- Invertibility of a line bundle section on a quasi-coherent complex identifies
it with the derived direct image of its restriction to the nonvanishing locus. -/
theorem isIso_unit_app_of_isIso_derivedTensorWithSection
    [HasDerivedCategory.{v'} (U).toScheme.Modules]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K)
    (hs : IsIso ((derivedTensorWithSection L s).app K)) :
    IsIso ((U).ι.derivedRestrictAdjunction.unit.app K) := by
  refine ((U).ι.isIso_derivedRestrictAdjunction_unit_app_iff
    (DQCoh.restrict _ hK)).mpr fun n ↦ ?_
  have := DQCoh.mem_iff.mp hK n
  have := (isIso_derivedTensorWithSection_app_iff L s K).mp hs n
  exact isIso_restrictAdjunction_unit_app_of_isIso_tensorWithSection _ s

end AlgebraicGeometry.Scheme.Modules
