/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.LinearAlgebra.Pi

/-!
# Products of subquotients

Taking the quotient of one submodule by the intersection with another commutes with
arbitrary products. This applies to arrays of coefficients with entrywise support bounds.
-/

public noncomputable section

namespace Submodule.Subquotient

variable {ι R : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (P Q : ∀ i, Submodule R (M i))

/-- The subquotient of two products is the product of the coordinate subquotients.
The two families need not be nested. -/
def piEquiv : (pi Set.univ P).Subquotient (pi Set.univ Q) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  let f := (LinearMap.piMap (fun i ↦ ((Q i).comap (P i).subtype).mkQ)).comp
    (Submodule.piEquiv P).toLinearMap
  (quotEquivOfEq _ _ (show (pi Set.univ Q).comap (pi Set.univ P).subtype = f.ker by
    ext x
    simp [f, Submodule.mem_pi, LinearMap.mem_ker, funext_iff, Quotient.mk_eq_zero])).trans
    (f.quotKerEquivOfSurjective
      ((Function.Surjective.piMap fun i ↦ mkQ_surjective _).comp (Submodule.piEquiv P).surjective))

@[simp]
theorem piEquiv_mk (x : pi Set.univ P) (i : ι) :
    piEquiv P Q (Quotient.mk x) i = Quotient.mk (Submodule.piEquiv P x i) := by
  rw [piEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk]
  rfl

end Submodule.Subquotient
