/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.Algebra.Algebra.Hom

/-!
# Representations on invariant subquotients

If two submodules are invariant under a representation, the first
modulo its intersection with the second inherits the action.
-/

public section

namespace Submodule.Subquotient

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (ρ : A →ₐ[R] Module.End R M)
    (hp : ∀ a, P ≤ P.comap (ρ a)) (hq : ∀ a, Q ≤ Q.comap (ρ a))

/-- The induced action on an invariant subquotient. -/
def action : A →ₐ[R] Module.End R (P.Subquotient Q) where
  toFun a := map (ρ a) (hp a) (hq a)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' a b := by
    simp only [_root_.map_mul]
    exact map_comp _ (hp b) (hq b) _ (hp a) (hq a)
  map_zero' := by simp
  map_add' a b := by
    simp only [_root_.map_add]
    exact map_add _ (hp a) (hq a) _ (hp b) (hq b)
  commutes' r := by
    ext x
    simp [Module.algebraMap_end_apply, ← Quotient.mk_smul]
    rfl

/-- The operator of each algebra element is its induced map on the quotient. -/
theorem action_apply (a : A) :
    action ρ hp hq a = map (ρ a) (hp a) (hq a) := by rfl

/-- On representatives the induced action is given by the original operator. -/
@[simp] theorem action_mk (a : A) (x : P) :
    action ρ hp hq a (Quotient.mk x) = Quotient.mk (⟨ρ a x, hp a x.property⟩ : P) := by
  rw [action_apply, map_mk]

end Submodule.Subquotient
