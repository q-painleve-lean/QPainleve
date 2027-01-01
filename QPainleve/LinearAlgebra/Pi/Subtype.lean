/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi
import TauCeti.LinearAlgebra.Prod

/-! # Splitting families of linear maps along a predicate -/

public section

/-- Splitting a family of maps along a predicate amounts to taking the
product of the two maps indexed by the complementary subtypes. -/
theorem LinearMap.piEquivPiSubtypeProd_comp_pi {ι R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) (p : ι → Prop) [DecidablePred p] :
    (LinearEquiv.piEquivPiSubtypeProd R p N).toLinearMap ∘ₗ LinearMap.pi f =
      (LinearMap.pi fun i : Subtype p ↦ f i.val).prod
        (LinearMap.pi fun i : {i // ¬p i} ↦ f i.val) :=
  LinearMap.ext fun x ↦ LinearEquiv.piEquivPiSubtypeProd_apply R p N (LinearMap.pi f x)

namespace LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) (p : ι → Prop)

local notation "F" => LinearMap.pi (fun i : Subtype p ↦ f i.val)
local notation "G" => LinearMap.pi (fun i : {i // ¬p i} ↦ f i.val)

/-- Solve the selected equations first, then solve the others on the
common kernel. No finiteness of the index set is required. -/
theorem surjective_pi_iff_subtype :
    Function.Surjective (LinearMap.pi f) ↔
      Function.Surjective F ∧ Function.Surjective ((G) ∘ₗ (F).ker.subtype) := by
  classical
  refine Iff.trans ?_ (surjective_prod_iff (f := F) (g := G))
  rw [← piEquivPiSubtypeProd_comp_pi]
  exact (EquivLike.comp_surjective _ (LinearEquiv.piEquivPiSubtypeProd R p N)).symm

end LinearMap
