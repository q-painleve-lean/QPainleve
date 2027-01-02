/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Basic
import QPainleve.AlgebraicGeometry.DifferenceConnection.Frobenius
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Semilinear.Equiv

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

private theorem isIso_linearization_of_bijective (hG : Function.Bijective G) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap
      σ.hom.functionFieldMap.hom W W).symm G) := by
  revert G
  rw [← Scheme.Hom.functionFieldEquiv_toRingHom σ.hom]
  exact fun g hg ↦ (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff
    σ.hom.functionFieldEquiv g).mpr hg

/-- Invert the linearization of the given generic shift without changing
the underlying bundle. -/
@[expose] def ofGenericShift : RationalDifferenceConnection σ :=
  haveI : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap
      σ.hom.functionFieldMap.hom W W).symm G) := by
    exact isIso_linearization_of_bijective σ B G hG
  ofGenericFiberIso B (FrobeniusModuleCat.ofFrobenius W G) (Iso.refl _)

@[simp] theorem ofGenericShift_bundle : (ofGenericShift σ B G hG).bundle = B := by rfl

/-- Extracting the semilinear operator recovers the original shift. -/
@[simp↓] theorem ofGenericShift_frobenius :
    (ofGenericShift σ B G hG).toFrobeniusModule.obj.frobenius = G := by
  have := isIso_linearization_of_bijective σ B G hG
  let M := FrobeniusModuleCat.ofFrobenius W G
  let e := toFrobeniusModuleOfGenericFiberIso (σ := σ) B M (Iso.refl _)
  have he : e.hom.hom.f = 𝟙 W :=
    toFrobeniusModuleOfGenericFiberIso_hom_hom_f B M (Iso.refl _)
  apply LinearMap.ext
  intro z
  have h := FrobeniusModuleCat.map_frobenius e.hom z
  erw [he, ModuleCat.id_apply, ModuleCat.id_apply] at h
  exact h.trans (DFunLike.congr_fun (FrobeniusModuleCat.frobenius_ofFrobenius W G) z)

/-- A rational connection on a fixed bundle is determined by the
semilinear action on its generic fibre. -/
theorem eq_ofGenericShift (A : RationalDifferenceConnection σ)
    (G : ((genericFiber X).obj A.bundle).obj →ₛₗ[σ.hom.functionFieldMap.hom]
      ((genericFiber X).obj A.bundle).obj) (hG : Function.Bijective G)
    (he : A.toFrobeniusModule.obj.frobenius = G) :
    A = ofGenericShift σ A.bundle G hG := by
  let D := ofGenericShift σ A.bundle G hG
  have hc := (A.comm_iff_semiconj_frobenius D (𝟙 _)).mpr (by
    intro z
    change A.toFrobeniusModule.obj.frobenius z =
      (ofGenericShift σ A.bundle G hG).toFrobeniusModule.obj.frobenius z
    rw [ofGenericShift_frobenius, he]
    rfl)
  erw [pullbackGenericMap_id, ObjectProperty.FullSubcategory.id_hom, Category.comp_id,
    Category.id_comp] at hc
  have hd : A.connectionIso = D.connectionIso := Iso.ext (ObjectProperty.hom_ext _ hc)
  exact (mk_bundle_connectionIso A).symm.trans
    ((congrArg (mk (σ := σ) A.bundle) hd).trans (mk_bundle_connectionIso D))

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
