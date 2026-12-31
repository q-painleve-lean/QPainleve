/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Index
public import QPainleve.LinearAlgebra.Pi.Pair
import TauCeti.Algebra.Module.LinearMap.Index

/-! # Eliminating two equations from a family of linear maps -/

public noncomputable section

open Submodule Module

universe u v

namespace LinearMap

section

variable {ι : Type u} {R M : Type*} {N : ι → Type v} [Semiring R]
    [AddCommMonoid M] [Module R M] [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) {a b : ι} (hab : a ≠ b)

include hab

/-- Restricting the remaining equations to the common kernel preserves
finiteness of the space of simultaneous solutions in both directions. -/
theorem finite_ker_pi_iff_of_pair :
    Module.Finite R (ker (pi f)) ↔
      Module.Finite R (ker ((pi fun i : {i : ι // ¬ (i = a ∨ i = b)} ↦ f i.val).comp
        (ker ((f a).prod (f b))).subtype)) := by
  rw [← ker_comp_of_ker_eq_bot (pi f)
      (ker_eq_bot_of_injective (LinearEquiv.piPairProdCompl R N hab).injective),
    LinearEquiv.piPairProdCompl_comp_pi]
  exact Module.Finite.equiv_iff (kerProdEquivKerCompSubtype _ _)

end

variable {ι : Type u} {R M : Type*} {N : ι → Type v} [Ring R]
    [AddCommGroup M] [Module R M] [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) {a b : ι} (hab : a ≠ b)

local notation "T" => {i : ι // ¬ (i = a ∨ i = b)}
local notation "F" => LinearMap.prod (f a) (f b)
local notation "G" => LinearMap.pi (fun i : T ↦ f (Subtype.val i))
local notation "e" => LinearEquiv.piPairProdCompl R N hab

/-- Split off two coordinates on the cokernel, keeping the other equations intact. -/
def quotientRangePiEquivProd :
    ((∀ i, N i) ⧸ range (pi f)) ≃ₗ[R]
      ((N a × N b) × (∀ i : T, N i.val)) ⧸ range ((F).prod (G)) :=
  Submodule.Quotient.equiv _ _ (e) (by
    rw [← range_comp, LinearEquiv.piPairProdCompl_comp_pi])

@[simp] theorem quotientRangePiEquivProd_mk (x : ∀ i, N i) :
    quotientRangePiEquivProd f hab (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((x a, x b), fun i : T ↦ x i.val) := by
  rw [quotientRangePiEquivProd, Submodule.Quotient.equiv_apply, mapQ_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.piPairProdCompl_apply]

@[simp] theorem quotientRangePiEquivProd_symm_mk
    (x : (N a × N b) × (∀ i : T, N i.val)) :
    (quotientRangePiEquivProd f hab).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((e).symm x) := by
  apply (quotientRangePiEquivProd f hab).symm_apply_eq.mpr
  rw [quotientRangePiEquivProd, Submodule.Quotient.equiv_apply, mapQ_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

include hab

/-- Finiteness of the simultaneous obstruction space is equivalent to finiteness
for the selected pair and for the remaining equations on their common kernel. -/
theorem finite_quotient_range_pi_iff_of_pair [IsNoetherianRing R] :
    Module.Finite R ((∀ i, N i) ⧸ range (pi f)) ↔
      Module.Finite R ((N a × N b) ⧸ range (F)) ∧
        Module.Finite R ((∀ i : T, N i.val) ⧸ range ((G).comp (ker (F)).subtype)) :=
  (Module.Finite.equiv_iff (quotientRangePiEquivProd f hab)).trans
    ((F).finite_quotient_range_prod_iff (G))

/-- The selected pair contributes its cokernel dimension with a minus sign. -/
theorem index_pi_eq_index_comp_ker_sub_of_pair [StrongRankCondition R]
    [HasRankNullity.{max u v} R] [hf : Module.Finite R ((∀ i, N i) ⧸ range (pi f))] :
    (pi f).index = ((G).comp (ker (F)).subtype).index -
      finrank R ((N a × N b) ⧸ range (F)) := by
  have hc := (Module.Finite.equiv_iff (quotientRangePiEquivProd f hab)).mp hf
  rw [← index_equiv_comp _ (e), LinearEquiv.piPairProdCompl_comp_pi, index_prod]

end LinearMap
