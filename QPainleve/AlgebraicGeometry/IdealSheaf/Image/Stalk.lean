/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic

/-! # The support of an image ideal via the map on stalks -/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

open Modules

variable {X : Scheme.{u}}

namespace Modules.Hom

/-- A point is off the subscheme defined by the image of a functional precisely when
the map on stalks is surjective. -/
@[simp] theorem epi_linearStalkFunctor_map_iff_notMem_support_imageIdealSheaf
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

variable {x : X} {M : X.Modules}

/-- Test vanishing of a functional at a point in any local frame at that
point. Only the stalk at that point needs to be free of rank one. -/
theorem mem_support_imageIdealSheaf_iff_residue_eq_zero [M.IsQuasicoherent]
    (s : M ⟶ Modules.unit X) (e : X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk x) :
    x ∈ s.imageIdealSheaf.support ↔
      IsLocalRing.residue (X.presheaf.stalk x)
        ((unitStalkLinearEquiv x).symm (s.stalkₗ x (e 1))) = 0 := by
  let := stalkModule (SheafOfModules.unit X.ringCatSheaf : X.Modules) x
  let f := (unitStalkLinearEquiv x).symm.toLinearMap.comp ((s.stalkₗ x).comp e.toLinearMap)
  rw [← not_iff_not, ← s.epi_linearStalkFunctor_map_iff_notMem_support_imageIdealSheaf,
    ModuleCat.epi_iff_surjective, ← ne_eq, residue_ne_zero_iff_isUnit]
  change Function.Surjective ((linearStalkFunctor x).map s).hom ↔ IsUnit (f 1)
  rw [linearStalkFunctor_map_hom]
  have hs : Function.Surjective f ↔ Function.Surjective (s.stalkₗ x) := by
    change Function.Surjective ((unitStalkLinearEquiv x).symm ∘ s.stalkₗ x ∘ e) ↔ _
    erw [EquivLike.comp_surjective, EquivLike.surjective_comp]
  erw [← hs]
  have he : f = LinearMap.toSpanSingleton _ _ (f 1) := by
    apply LinearMap.ext_ring
    simp
  rw [← LinearMap.range_eq_top, he, LinearMap.range_toSpanSingleton, Ideal.span_singleton_eq_top]
  simp

end Modules.Hom

end AlgebraicGeometry.Scheme
