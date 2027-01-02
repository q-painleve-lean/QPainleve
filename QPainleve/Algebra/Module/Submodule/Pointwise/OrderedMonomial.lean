/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise.Scalar
import QPainleve.Algebra.Module.Submodule.Pointwise
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Algebra.Group.OrderedMonomial.Action

/-! # Submodule images under shears of ordered monomials -/

public section

open scoped Pointwise
open MonomialFiber LinearEquiv

namespace Submodule

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {z F : M ≃ₗ[R] M} {z' F' : N ≃ₗ[R] N}
    {k : ℤ} {b c p : Rˣ}

/-- A linear map intertwining two operators up to a shear and unit factors
takes translates by any ordered monomial to translates by the sheared monomial.
Only the source pair needs a commutation relation. -/
theorem map_ordered_zpow_smul_of_shear {e : M →ₗ[R] N}
    (hc : ∀ x, e (z x) = (b : R) • z' (e x))
    (hs : ∀ x, e ((z ^ k * F) x) = (c : R) • F' (e x))
    (hF : F * z = smulOfUnit p * z * F)
    (P : Submodule R M) (u v n : ℤ) :
    ((z ^ u * F ^ v) ^ n • P).map e =
      (z' ^ (u - k * v) * F' ^ v) ^ n • P.map e := by
  rw [← ordered_shear_zpow_smul (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    hF (smulOfUnit_smul p P) u v k n,
    ← ordered_rescale_zpow_smul (smulOfUnit_commute b z') (smulOfUnit_commute b F')
      (smulOfUnit_commute c z') (smulOfUnit_commute c F')
      (smulOfUnit_smul b _) (smulOfUnit_smul c _) (u - k * v) v n]
  have E := MulAction.apply_ordered_smul (f := e) (z := z) (F := z ^ k * F)
    (z' := smulOfUnit b * z') (F' := smulOfUnit c * F') hc hs (u - k * v) v
  exact (Submodule.smul_map_restrictScalars_of_forall (S := R) e _ _
    (fun x ↦ (TauCeti.apply_zpow_smul E n x).symm) P).symm

end Submodule
