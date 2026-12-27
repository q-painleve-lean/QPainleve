/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Scalar action on subquotient coordinates
-/

public section

namespace Submodule.Subquotient

variable {R A M : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    [AddCommGroup M] [Module R M]

/-- A coordinate with values in `p` has the prescribed eigenvalue modulo `q`
exactly when the ambient error takes values in `q`. No stability of either
submodule under the operator on the source is needed. -/
theorem mkQ_comp_apply_eq_smul_iff (p q : Submodule R M) (g : A →ₗ[R] p)
    (X : A → A) (ξ : R) :
    (∀ x, ((q.comap p.subtype).mkQ ∘ₗ g) (X x) = ξ • ((q.comap p.subtype).mkQ ∘ₗ g) x) ↔
      ∀ x, (g (X x) : M) - ξ • (g x : M) ∈ q := by
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mkQ_apply, mkQ_apply, ← Quotient.mk_smul]
  exact mk_eq_mk_iff (g (X x)) (ξ • g x)

end Submodule.Subquotient
