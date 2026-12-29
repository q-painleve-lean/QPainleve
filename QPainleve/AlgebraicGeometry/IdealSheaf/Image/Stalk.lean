/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # The support of an image ideal via the map on stalks -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}}

namespace IdealSheafData

/-- The ideal inclusion is an isomorphism on stalks precisely off the closed subscheme. -/
theorem isIso_linearStalkFunctor_map_sheafι_iff (I : X.IdealSheafData) (x : X) :
    IsIso ((linearStalkFunctor x).map I.sheafι) ↔ x ∉ I.support := by
  refine Iff.trans (I.shortExact_toPushforwardSubscheme.map (linearStalkFunctor x)).isIso_f_iff ?_
  change Limits.IsZero ((linearStalkFunctor x).obj I.pushforwardSubscheme) ↔ _
  rw [ModuleCat.isZero_iff_subsingleton, ← not_nontrivial_iff_subsingleton]
  change (¬ Nontrivial (I.pushforwardSubscheme.presheaf.stalk x)) ↔ _
  rw [← mem_stalkSupport]
  have h : I.pushforwardSubscheme.stalkSupport = Set.range I.subschemeι :=
    stalkSupport_eq_range I.subschemeι I.subschemeι.isClosedEmbedding
      ⟨Modules.unit I.subscheme, inferInstance⟩ (Iso.refl _)
  rw [h, I.range_subschemeι]
  rfl

end IdealSheafData

namespace Modules.Hom

/-- A point is off the subscheme defined by the image of a functional precisely when
the map on stalks is surjective. -/
theorem epi_linearStalkFunctor_map_iff_notMem_support_imageIdealSheaf
    {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ Modules.unit X) (x : X) :
    Epi ((linearStalkFunctor x).map φ) ↔ x ∉ φ.imageIdealSheaf.support := by
  rw [← φ.imageIdealSheaf.isIso_linearStalkFunctor_map_sheafι_iff x]
  have h := congrArg (linearStalkFunctor x).map φ.toImageIdealSheaf_ι
  erw [Functor.map_comp] at h
  constructor
  · intro
    have := epi_of_epi_fac h
    have : Mono ((linearStalkFunctor x).map φ.imageIdealSheaf.sheafι) :=
      (φ.imageIdealSheaf.shortExact_toPushforwardSubscheme.map
        (linearStalkFunctor x)).mono_f
    exact isIso_of_mono_of_epi _
  · intro
    rw [← h]
    infer_instance

/-- For maps of line bundles, surjectivity at a point already gives an isomorphism. -/
theorem isIso_linearStalkFunctor_map_of_epi
    {M N : X.Modules} [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X N]
    (φ : M ⟶ N) (x : X) [Epi ((linearStalkFunctor x).map φ)] :
    IsIso ((linearStalkFunctor x).map φ) := by
  let e := (nonempty_linearEquiv_stalk_of_isInvertible M x).some
  let d := (nonempty_linearEquiv_stalk_of_isInvertible N x).some
  have := Module.Finite.equiv d
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact OrzechProperty.bijective_of_surjective_of_injective
    (e.symm.trans d).toLinearMap ((linearStalkFunctor x).map φ).hom
    (e.symm.trans d).injective ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end Modules.Hom

end AlgebraicGeometry.Scheme
