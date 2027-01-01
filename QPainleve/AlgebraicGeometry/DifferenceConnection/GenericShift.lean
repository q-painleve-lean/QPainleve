/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Semilinear.Equiv

/-! # Rational connections from a semilinear bijection on a prescribed generic fiber -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] (σ : X ≅ X)
    (B : FiniteLocallyFreeSheaf X)
    (G : ((genericFiber X).obj B).obj →ₛₗ[σ.hom.functionFieldMap.hom]
      ((genericFiber X).obj B).obj) (hG : Function.Bijective G)

local notation "W" => ObjectProperty.FullSubcategory.obj (Functor.obj (genericFiber X) B)

/-- Invert the linearization of the given generic shift without changing
the underlying bundle. -/
@[expose] def ofGenericShift : RationalDifferenceConnection σ :=
  haveI : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap
      σ.hom.functionFieldMap.hom W W).symm G) := by
    revert G
    rw [← Scheme.Hom.functionFieldEquiv_toRingHom σ.hom]
    exact fun g hg ↦ (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff
      σ.hom.functionFieldEquiv g).mpr hg
  ofGenericFiberIso B (FrobeniusModuleCat.ofFrobenius W G) (Iso.refl _)

@[simp] theorem ofGenericShift_bundle : (ofGenericShift σ B G hG).bundle = B := by rfl

/-- Extracting the semilinear operator recovers the original shift. -/
@[simp↓] theorem ofGenericShift_frobenius :
    (ofGenericShift σ B G hG).toFrobeniusModule.obj.frobenius = G := by
  have : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap
      σ.hom.functionFieldMap.hom W W).symm G) := by
    revert G
    rw [← Scheme.Hom.functionFieldEquiv_toRingHom σ.hom]
    exact fun g hg ↦ (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff
      σ.hom.functionFieldEquiv g).mpr hg
  let M := FrobeniusModuleCat.ofFrobenius W G
  let e := toFrobeniusModuleOfGenericFiberIso (σ := σ) B M (Iso.refl _)
  have he : e.hom.hom.f = 𝟙 W :=
    toFrobeniusModuleOfGenericFiberIso_hom_hom_f B M (Iso.refl _)
  apply LinearMap.ext
  intro z
  have h := FrobeniusModuleCat.map_frobenius e.hom z
  erw [he, ModuleCat.id_apply, ModuleCat.id_apply] at h
  exact h.trans (DFunLike.congr_fun (FrobeniusModuleCat.frobenius_ofFrobenius W G) z)

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
