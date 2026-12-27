/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Scalar extension of an endpoint shift

Transport the degree of a filtered automorphism to the images of the
steps after arbitrary base change. Separatedness of those images is a
separate hypothesis. Exhaustivity passes automatically.
-/

public section

open scoped TensorProduct

namespace LinearEquiv

/-- A fixed-degree shift remains a shift on the images of the steps, even
when extension is not flat and the original inclusions need not stay injective. -/
theorem baseChange_mem_step_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {F : ℤ → Submodule R M} {b : ℤ} {T : M ≃ₗ[R] M}
    (ht : ∀ n, (F n).map T.toLinearMap = F (n + b))
    (S : Type*) [Semiring S] [Algebra R S] (n : ℤ) (x : S ⊗[R] M) :
    T.baseChange R S M M x ∈ (F (n + b)).baseChange S ↔ x ∈ (F n).baseChange S := by
  rw [← ht, Submodule.baseChange_map]
  change _ ∈ Submodule.map (T.baseChange R S M M).toLinearMap _ ↔ _
  rw [Submodule.mem_map_equiv, symm_apply_apply]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ℤ → Submodule R M} {b : ℤ} {T : M ≃ₗ[R] M}
  (hF : Antitone F) (hex : ⨆ n, F n = ⊤)
  (ht : ∀ n, (F n).map T.toLinearMap = F (n + b)) (hb : b ≠ 0)

include hF hex ht hb

/-- The nonvertical degree criterion on any field fiber. -/
theorem linearIndependent_zpow_baseChange_of_shift (K : Type*) [DivisionRing K] [Algebra R K]
    (hsep : ⨅ n, (F n).baseChange K = ⊥) {x : K ⊗[R] M} (hx : x ≠ 0) :
    LinearIndependent K (fun m : ℤ ↦ (T.baseChange R K M M ^ m) x) := by
  apply linearIndependent_zpow_of_shift (F := fun n ↦ (F n).baseChange K)
    (fun _ _ h ↦ Submodule.baseChange_mono _ (hF h)) _ hsep
    (baseChange_mem_step_iff ht K) hb hx
  rw [← Submodule.baseChange_iSup, hex, Submodule.baseChange_top]

/-- Every factor X − u with u a unit acts injectively after extension to any
algebra where the endpoint filtration remains separated. -/
theorem injective_baseChange_sub_smul_of_shift (S : Type*) [Ring S] [Algebra R S]
    (hsep : ⨅ n, (F n).baseChange S = ⊥) (u : Rˣ) :
    Function.Injective ((T.toLinearMap - (u : R) • LinearMap.id).baseChange S) := by
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_id]
  have hi := LinearMap.injective_sub_smul_of_shift
    (T := (T.baseChange R S M M).toLinearMap) (baseChange_mem_step_iff ht S)
    (fun _ _ h ↦ Submodule.baseChange_mono _ (hF h))
    (by rw [← Submodule.baseChange_iSup, hex, Submodule.baseChange_top]) hsep hb
    (Units.map (algebraMap R S).toMonoidHom u)
  simpa only [Units.coe_map, RingHom.coe_toMonoidHom, IsScalarTower.algebraMap_smul] using! hi

end LinearEquiv
