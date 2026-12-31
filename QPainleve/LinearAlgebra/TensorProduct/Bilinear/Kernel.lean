/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Transport
import TauCeti.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Evaluating solutions after a second extension of scalars -/

public section

open Function TensorProduct

namespace LinearMap

variable {R M N V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W)
    (S T : Type*) [CommSemiring S] [CommSemiring T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T]

/-- Restricting the first variable to a submodule and extending scalars
tests precisely the vectors in its extended image. -/
theorem exists_baseChange₂_comp_subtype_apply_iff (P : Submodule R M)
    (S : Type*) [CommSemiring S] [Algebra R S]
    (p : (S ⊗[R] V →ₗ[S] S ⊗[R] W) → Prop) :
    (∃ x, p ((b.comp P.subtype).baseChange₂ S x)) ↔ ∃ x ∈ P.baseChange S,
      p (b.baseChange₂ S x) := by
  have he : range (P.subtype.baseChange S) = P.baseChange S := by
    rw [range_baseChange, Submodule.range_subtype]
  rw [baseChange₂_comp, ← he]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩

/-- If the kernel commutes with the second extension, one can test for
an isomorphism over the top ring using parameters in the extension of
the intermediate solution module. -/
theorem exists_bijective_baseChange₂_apply_ker_iff
    (hk : ker ((d.baseChange S).baseChange T) = (ker (d.baseChange S)).baseChange T) :
    (∃ x, Bijective (((b.baseChange₂ S).comp (ker (d.baseChange S)).subtype).baseChange₂ T x)) ↔
      ∃ x ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T x) := by
  rw [exists_baseChange₂_comp_subtype_apply_iff _ _ _ (fun f ↦ Bijective f), ← hk,
    baseChange_baseChange, LinearEquiv.ker_comp, ker_comp]
  let e := AlgebraTensorModule.cancelBaseChange R S T T M
  rw [e.surjective.exists (p := fun x ↦ x ∈ ker (d.baseChange T) ∧ Bijective (b.baseChange₂ T x))]
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    bijective_baseChange₂_baseChange₂_apply_iff, e]

open AlgebraTensorModule in
/-- If the kernel commutes with the second extension, scalar extension
of the image under evaluation against that kernel gives exactly the
image under evaluation against the kernel over the top ring. -/
theorem map_cancelBaseChange_baseChange_map₂_ker {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (P : Submodule R V)
    (hk : ker ((d.baseChange S).baseChange T) = (ker (d.baseChange S)).baseChange T) :
    ((Submodule.map₂ (b.baseChange₂ S) (ker (d.baseChange S)) (P.baseChange S)).baseChange T).map
      (cancelBaseChange R S T T W).toLinearMap =
      Submodule.map₂ (b.baseChange₂ T) (ker (d.baseChange T)) (P.baseChange T) := by
  rw [Submodule.baseChange_map₂, LinearMap.map_cancelBaseChange_map₂,
    Submodule.map_cancelBaseChange_baseChange_baseChange, ← hk, baseChange_baseChange,
    LinearEquiv.ker_comp, ker_comp, Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _)]

end LinearMap
