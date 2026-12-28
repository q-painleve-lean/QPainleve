/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.KoszulDiff
public import Mathlib.RingTheory.Flat.Basic

/-! # Restriction of the Koszul differential to a pair of submodules -/

public noncomputable section

open TensorProduct TauCeti

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {U V : Submodule R M} (z : A) (hv : V ≤ U)
    (hz : V ≤ U.comap (Algebra.lsmul R R M z))

/-- The relation equating scalar multiplication by `z` with its action on
the generators in `V` whose images are again among the generators in `U`. -/
def koszulRelation : A ⊗[R] V →ₗ[A] A ⊗[R] U :=
  z • (inclusion hv).baseChange A -
    ((Algebra.lsmul R R M z).restrict (p := V) (q := U) (fun _ hx ↦ hz hx)).baseChange A

/-- On arbitrary tensors the restricted relation is the difference of the
base changes of inclusion (scaled by `z`) and multiplication by `z`. -/
theorem koszulRelation_def :
    koszulRelation z hv hz =
      z • (inclusion hv).baseChange A -
        ((Algebra.lsmul R R M z).restrict (p := V) (q := U) (fun _ hx ↦ hz hx)).baseChange A := by
  rfl

@[simp]
theorem koszulRelation_tmul (a : A) (x : V) :
    koszulRelation z hv hz (a ⊗ₜ x) =
      (z * a) ⊗ₜ (inclusion hv x) - a ⊗ₜ (⟨z • x.val, hz x.prop⟩ : U) := by
  simp [koszulRelation_def, smul_tmul']
  rfl

/-- The relation map is the restriction of the ambient Koszul differential. -/
theorem subtype_comp_koszulRelation :
    (U.subtype.baseChange A).comp (koszulRelation z hv hz) =
      (koszulDiff R z M).comp (V.subtype.baseChange A) := by
  ext x
  simp

/-- Injectivity descends to the restricted relations under a flat scalar extension. -/
theorem koszulRelation_injective [Module.Flat R A]
    (hd : Function.Injective (koszulDiff R z M)) :
    Function.Injective (koszulRelation z hv hz) := by
  have hi : Function.Injective (V.subtype.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap V.subtype V.subtype_injective
  intro x y he
  apply hi
  apply hd
  change ((koszulDiff R z M).comp (V.subtype.baseChange A)) x = _
  rw [← subtype_comp_koszulRelation z hv hz, LinearMap.comp_apply, he]
  exact DFunLike.congr_fun (subtype_comp_koszulRelation z hv hz) y

end Submodule
