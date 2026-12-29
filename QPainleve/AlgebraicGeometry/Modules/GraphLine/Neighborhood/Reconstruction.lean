/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.DirectImage
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Neighborhood
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Neighborhood.Sheaf

/-! # Closed graph reconstruction from affine neighbourhoods varying with the base -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) {K : DerivedCategory X.Modules}

/-- The original direct image line determines the coefficient globally,
even if the affine neighbourhood of the support exists only locally.
There is no separatedness assumption on the ambient morphism. -/
theorem
  nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section_of_affineNeighborhood
    (hK : DQCoh X K) (h : f.HasLocallyAffineNeighborhood (closure (cohomologySupport K)))
    (n : ℤ) (L : InvertibleSheaf S) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  rw [f.nonempty_iso_singleFunctor_totalDirectImage_iff_of_hasLocallyAffineNeighborhood hK h]
  symm
  apply existsUnique_closed_section_iff_exists_singleFunctor_pushforward
  intro M e d
  have : M.IsQuasicoherent :=
    (DQCoh.singleFunctor_obj_mem_iff M n).mp ((DQCoh X).prop_of_iso e hK)
  rw [cohomologySupport_eq_of_iso e, cohomologySupport_singleFunctor] at h
  exact (f.graphLineProperty_iff_isInvertible_pushforward_of_hasLocallyAffineNeighborhood
    (Core.mk M) h).mpr ((SheafOfModules.isInvertible S).prop_of_iso d.symm L.property)

end AlgebraicGeometry.Scheme.Hom
