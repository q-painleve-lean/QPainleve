/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Detecting maps on a separated family of quotients
-/

public section

namespace Submodule.Subquotient

variable {R M N ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : Submodule R M} {Q : Submodule R N}
  {U : ι → Submodule R M} {V : ι → Submodule R N} {f g : M →ₗ[R] N}

/-- Coincidence on every quotient detects equality on the numerator if the
target denominators have zero intersection inside the target numerator. -/
theorem eqOn_of_map_eq (hf : P ≤ Q.comap f) (hg : P ≤ Q.comap g)
    (hu : ∀ i, U i ≤ (V i).comap f) (hv : ∀ i, U i ≤ (V i).comap g)
    (hs : Disjoint Q (⨅ i, V i)) (he : ∀ i, map f hf (hu i) = map g hg (hv i)) :
    Set.EqOn f g P := by
  intro x hx
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp hs) _ (Q.sub_mem (hf hx) (hg hx))
  apply (mem_iInf _).mpr
  intro i
  have hh := LinearMap.congr_fun (he i) (Submodule.Quotient.mk (⟨x, hx⟩ : P))
  simp only [map_mk, mk_eq_mk_iff] at hh
  exact hh

end Submodule.Subquotient
