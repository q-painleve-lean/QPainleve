/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod

/-!
# Index of a pair of maps from one module

The first component may have infinite kernel. After restricting the second
component to this kernel, only the cokernel of the first component remains
as a correction to the index.
-/

public noncomputable section

open Submodule Module

namespace LinearMap

section

variable {R M P Q : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (f : M →ₗ[R] P) (g : M →ₗ[R] Q)

/-- Restricting the second map to the kernel of the first preserves the
simultaneous solutions. -/
def kerProdEquivKerCompSubtype :
    ker (f.prod g) ≃ₗ[R] ker (g.comp (ker f).subtype) :=
  (LinearEquiv.ofEq _ _ (ker_prod f g)).trans <|
    (Submodule.submoduleOfEquivInf (ker g) (ker f)).symm.trans <|
      LinearEquiv.ofEq _ _ (ker_comp _ _).symm

@[simp] theorem coe_kerProdEquivKerCompSubtype_apply (x : ker (f.prod g)) :
    (f.kerProdEquivKerCompSubtype g x).val.val = x.val := by rfl

@[simp] theorem coe_kerProdEquivKerCompSubtype_symm_apply (x : ker (g.comp (ker f).subtype)) :
    ((f.kerProdEquivKerCompSubtype g).symm x).val = x.val.val := by rfl

end

universe v w

variable {R M : Type*} {P : Type v} {Q : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : M →ₗ[R] P) (g : M →ₗ[R] Q)

/-- Finite cokernels of the first map and the restricted second map
give a finite cokernel for the pair. -/
theorem finite_quotient_range_prod [Module.Finite R (P ⧸ range f)]
    [Module.Finite R (Q ⧸ range (g.comp (ker f).subtype))] :
    Module.Finite R ((P × Q) ⧸ range (f.prod g)) :=
  Module.Finite.of_exact (f.exact_quotientRangeProdInr_quotientRangeProdFst g)
    (f.surjective_quotientRangeProdFst g)

/-- Over a Noetherian ring, finiteness of both smaller cokernels is necessary as well. -/
theorem finite_quotient_range_prod_iff [IsNoetherianRing R] :
    Module.Finite R ((P × Q) ⧸ range (f.prod g)) ↔
      Module.Finite R (P ⧸ range f) ∧ Module.Finite R (Q ⧸ range (g.comp (ker f).subtype)) := by
  constructor
  · intro h
    exact ⟨Module.Finite.of_surjective _ (f.surjective_quotientRangeProdFst g),
      Module.Finite.of_injective _ (f.injective_quotientRangeProdInr g)⟩
  · rintro ⟨_, _⟩
    exact f.finite_quotient_range_prod g

variable [StrongRankCondition R] [HasRankNullity.{max v w} R]
    [Module.Finite R ((P × Q) ⧸ range (f.prod g))]

/-- The two cokernel dimensions add even when the first map is not surjective. -/
theorem finrank_quotient_range_prod :
    finrank R ((P × Q) ⧸ range (f.prod g)) =
      finrank R (Q ⧸ range (g.comp (ker f).subtype)) + finrank R (P ⧸ range f) :=
  (f.exact_quotientRangeProdInr_quotientRangeProdFst g).finrank_eq_add
    (f.injective_quotientRangeProdInr g) (f.surjective_quotientRangeProdFst g)

/-- Eliminating the first component costs exactly its cokernel dimension.
The formula for the numerical index needs no finiteness of either kernel. -/
theorem index_prod :
    (f.prod g).index = (g.comp (ker f).subtype).index - finrank R (P ⧸ range f) := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, (f.kerProdEquivKerCompSubtype g).finrank_eq,
    finrank_quotient_range_prod]
  omega

end LinearMap
