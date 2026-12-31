/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import TauCeti.RingTheory.Finiteness.Nakayama.Basic

/-! # Testing simultaneous lifting on fibers -/

public section

namespace Submodule

open LinearMap Function

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- With finite cokernel, simultaneous lifting can be checked after
extension to one algebra over each closed point. Neither the source
nor the individual quotients need be finite. -/
theorem surjective_pi_mkQ_of_forall_exists_baseChange [Finite ι] (P : ι → Submodule R M)
    (hc : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ)))
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Ring K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
        Surjective (LinearMap.pi fun i ↦ ((P i).baseChange K).mkQ)) :
    Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  apply range_eq_top.mp
  apply eq_top_of_forall_exists_baseChange_eq_top
  intro m hm
  obtain ⟨K, _, _, hmK, hs⟩ := h m hm
  refine ⟨K, inferInstance, inferInstance, hmK, ?_⟩
  rw [← range_baseChange, range_eq_top]
  rw [← piQuotientBaseChange_comp] at hs
  exact (EquivLike.comp_surjective _ (piQuotientBaseChange K P)).mp hs

end Submodule
