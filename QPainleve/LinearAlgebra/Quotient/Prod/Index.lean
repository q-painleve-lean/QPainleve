/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Exact
import TauCeti.LinearAlgebra.Submodule.Prod.Basic

/-!
# Index of a pair of maps from one module

The first component may have infinite kernel. After restricting the second
component to this kernel, only the cokernel of the first component remains
as a correction to the index.
-/

public noncomputable section

open Submodule Module

namespace LinearMap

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

/-- The obstruction left after both individual cokernels have been removed
is the common domain modulo the sum of the two kernels. -/
def quotientSupKerEquivKerCokernelProdToProd :
    (M ⧸ (ker f ⊔ ker g)) ≃ₗ[R] ker (cokernelProdToProd f g) :=
  (Submodule.quotEquivOfEq _ _ (ker_toCokernelProd f g).symm).trans
    ((toCokernelProd f g).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (exact_toCokernelProd_cokernelProdToProd f g).linearMap_ker_eq.symm))

@[simp] theorem quotientSupKerEquivKerCokernelProdToProd_mk (x : M) :
    (quotientSupKerEquivKerCokernelProdToProd f g (Submodule.Quotient.mk x)).val =
      toCokernelProd f g x := by
  rfl

/-- If the gluing obstruction is finite, finiteness of the simultaneous
cokernel reduces to finiteness of the two individual cokernels. -/
theorem finite_quotient_range_prod_iff_of_finite_quotient_sup_ker
    [Module.Finite R (M ⧸ (ker f ⊔ ker g))] :
    Module.Finite R ((P × Q) ⧸ range (f.prod g)) ↔
      Module.Finite R (P ⧸ range f) ∧ Module.Finite R (Q ⧸ range g) := by
  have hs := surjective_cokernelProdToProd f g
  constructor
  · intro h
    have hfg := (Module.Finite.of_surjective _ hs).fg_top
    rw [← Submodule.prod_top, Submodule.fg_prod_iff] at hfg
    exact ⟨⟨hfg.1⟩, ⟨hfg.2⟩⟩
  · rintro ⟨_, _⟩
    have := Module.Finite.equiv (quotientSupKerEquivKerCokernelProdToProd f g)
    exact Module.Finite.of_exact (exact_subtype_ker_map _) hs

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

/-- The simultaneous cokernel counts the gluing obstruction and the
two individual cokernels, with no finiteness assumption on the domain. -/
theorem finrank_quotient_range_prod_eq_add_cokernels :
    finrank R ((P × Q) ⧸ range (f.prod g)) =
      finrank R (M ⧸ (ker f ⊔ ker g)) + (finrank R (P ⧸ range f) + finrank R (Q ⧸ range g)) := by
  have hs := surjective_cokernelProdToProd f g
  have := Module.Finite.of_surjective _ hs
  rw [(exact_subtype_ker_map _).finrank_eq_add (Submodule.subtype_injective _) hs,
    ← (quotientSupKerEquivKerCokernelProdToProd f g).finrank_eq,
    (Function.Exact.inl_snd (R := R) (M := P ⧸ range f) (N := Q ⧸ range g)).finrank_eq_add
      inl_injective snd_surjective]

end LinearMap
