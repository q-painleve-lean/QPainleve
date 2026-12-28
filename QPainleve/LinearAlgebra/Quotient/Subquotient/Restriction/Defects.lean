/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import TauCeti.LinearAlgebra.LinearMap.Range

/-! # One-sided changes of a family of steps -/

public section

namespace Submodule.Subquotient

open LinearMap Module Function

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P Q : ι → Submodule R M)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "E" => (LinearMap.pi fun i ↦ mkQ (Q i))

/-- If the old kernel and the product of the gains are Noetherian,
the new kernel is finitely generated. The losses are unrestricted. -/
theorem finite_ker_pi_mkQ_of_subquotient [IsNoetherian R (∀ i, (Q i).Subquotient (P i))]
    (hk : IsNoetherian R (ker D)) : Module.Finite R (ker E) := by
  rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (P i)] at hk
  rw [ker_pi, iInf_congr fun i ↦ ker_mkQ (Q i)]
  apply finite_iInf_of_subquotient Q P
  exact Module.Finite.of_injective _ (inclusion_injective (inf_le_right :
    (⨅ i, Q i) ⊓ (⨅ i, P i) ≤ ⨅ i, P i))

/-- Shrinking the steps by a finite product of intervals preserves
finiteness of the cokernel. The gains in the other direction are unrestricted. -/
theorem finite_cokernel_pi_mkQ_of_subquotient [Module.Finite R (∀ i, (P i).Subquotient (Q i))]
    (hc : Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D)) :
    Module.Finite R ((∀ i, M ⧸ Q i) ⧸ LinearMap.range E) := by
  have H : Module.Finite R (∀ i, (P i).Subquotient ((P ⊓ Q) i)) := by
    change Module.Finite R (∀ i, P i ⧸ ((P i ⊓ Q i).comap (P i).subtype))
    have h (i) : (P i ⊓ Q i).comap (P i).subtype = (Q i).comap (P i).subtype := by
      rw [comap_inf, comap_subtype_eq_top.mpr le_rfl, top_inf_eq]
    exact Module.Finite.equiv (LinearEquiv.piCongrRight fun i ↦
      Submodule.quotEquivOfEq _ _ (h i).symm)
  have := finite_cokernel_pi_mkQ P (P ⊓ Q) inf_le_left hc
  let p := LinearMap.piMap fun i ↦ factor (inf_le_right : (P ⊓ Q) i ≤ Q i)
  have he : p ∘ₗ (LinearMap.pi fun i ↦ ((P ⊓ Q) i).mkQ) = E ∘ₗ LinearMap.id :=
    piMap_factor_comp_pi_mkQ Q (P ⊓ Q) inf_le_right
  have hs : Surjective p := Surjective.piMap fun i ↦
    factor_surjective (inf_le_right : (P ⊓ Q) i ≤ Q i)
  exact Module.Finite.of_surjective _
    (mapQ_surjective _ _ p (range_le_comap_range_of_comp_eq he) hs)

end Submodule.Subquotient
