/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Basic
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.LinearAlgebra.Pi

/-! # Eliminating a subfamily of linear equations -/

public section

namespace LinearMap

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) (p : ι → Prop)

local notation "F" => LinearMap.pi (fun i : Subtype p ↦ f i.val)
local notation "G" => LinearMap.pi (fun i : {i // ¬p i} ↦ f i.val)

private theorem piEquivPiSubtypeProd_comp_pi [DecidablePred p] :
    (LinearEquiv.piEquivPiSubtypeProd R p N).toLinearMap ∘ₗ LinearMap.pi f = (F).prod (G) :=
  LinearMap.ext fun x ↦ LinearEquiv.piEquivPiSubtypeProd_apply R p N (LinearMap.pi f x)

/-- Solve the selected equations first, then solve the others on the
common kernel. No finiteness of the index set is required. -/
theorem surjective_pi_iff_subtype :
    Function.Surjective (LinearMap.pi f) ↔
      Function.Surjective F ∧ Function.Surjective ((G) ∘ₗ (F).ker.subtype) := by
  classical
  refine Iff.trans ?_ (surjective_prod_iff (f := F) (g := G))
  rw [← piEquivPiSubtypeProd_comp_pi]
  exact (EquivLike.comp_surjective _ (LinearEquiv.piEquivPiSubtypeProd R p N)).symm

/-- A finite cokernel for the whole family suffices to test
solvability on a subfamily by finite-module criteria. -/
theorem finite_quotient_range_pi_subtype
    (h : Module.Finite R ((∀ i, N i) ⧸ range (LinearMap.pi f))) :
    Module.Finite R ((∀ i : Subtype p, N i.val) ⧸ range F) := by
  classical
  have := Module.Finite.equiv (cokerEquivOfComp (f := LinearMap.pi f) (g := (F).prod (G))
    (LinearEquiv.refl R M) _ (piEquivPiSubtypeProd_comp_pi f p))
  exact Module.Finite.of_surjective _ (surjective_quotientRangeProdFst (F) (G))

/-- If the selected equations can always be solved, the residual
equations on their common kernel have the same cokernel as the full system. -/
theorem nonempty_quotientRangePiEquivSubtype (h : Function.Surjective F) :
    Nonempty (((∀ i, N i) ⧸ range (LinearMap.pi f)) ≃ₗ[R]
      ((∀ i : {i // ¬p i}, N i.val) ⧸ range ((G) ∘ₗ (F).ker.subtype))) := by
  classical
  exact ⟨(cokerEquivOfComp (f := LinearMap.pi f) (g := (F).prod (G))
    (LinearEquiv.refl R M) _ (piEquivPiSubtypeProd_comp_pi f p)).trans
      (quotientRangeProdEquiv _ _ h).symm⟩

end LinearMap
