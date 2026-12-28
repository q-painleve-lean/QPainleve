/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Representations on invariant subquotients

If the numerator and its intersection with the denominator are invariant,
the induced representation acts on the subquotient.
-/

public section

namespace Submodule.Subquotient

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (ρ : A →ₐ[R] Module.End R M)
    (hp : ∀ a, P ≤ P.comap (ρ a)) (hq : ∀ a, P ⊓ Q ≤ Q.comap (ρ a))

/-- The induced action on an invariant subquotient. -/
def action : A →ₐ[R] Module.End R (P.Subquotient Q) where
  toFun a := mapQ _ _ ((ρ a).restrict fun _ hx ↦ hp a hx)
    fun x hx ↦ hq a (show x.val ∈ P ⊓ Q from ⟨x.property, hx⟩)
  map_one' := by
    ext x
    simp [Module.End.one_eq_id]
    rfl
  map_mul' a b := by
    ext x
    simp only [LinearMap.comp_apply, mkQ_apply, mul_apply_eq_comp, mapQ_apply,
      _root_.map_mul]
    rfl
  map_zero' := by
    ext x
    simp
  map_add' a b := by
    ext x
    simp only [LinearMap.comp_apply, mkQ_apply, LinearMap.add_apply, mapQ_apply,
      _root_.map_add]
    rfl
  commutes' r := by
    ext x
    simp [Module.algebraMap_end_apply, ← Quotient.mk_smul]
    rfl

/-- On representatives the induced action is given by the original operator. -/
@[simp] theorem action_mk (a : A) (x : P) :
    action ρ hp hq a (Quotient.mk x) = Quotient.mk (⟨ρ a x, hp a x.property⟩ : P) := by rfl

/-- The representative formula characterizes the action uniquely. -/
theorem eq_action_iff (σ : A →ₐ[R] Module.End R (P.Subquotient Q)) :
    σ = action ρ hp hq ↔ ∀ (a : A) (x : P), σ a (Quotient.mk x) =
      Quotient.mk (⟨ρ a x, hp a x.property⟩ : P) := by
  refine ⟨by rintro rfl; exact action_mk ρ hp hq, fun he ↦ ?_⟩
  ext a x
  exact he a x

/-- A map induced by an ambient intertwiner is equivariant. -/
theorem map_action {V : Type*} [AddCommGroup V] [Module R V]
    {P' Q' : Submodule R V} (σ : A →ₐ[R] Module.End R V)
    (hp' : ∀ a, P' ≤ P'.comap (σ a)) (hq' : ∀ a, P' ⊓ Q' ≤ Q'.comap (σ a))
    (f : M →ₗ[R] V) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (a : A) (hf : ∀ x ∈ P, f (ρ a x) = σ a (f x)) :
    map f hP hQ ∘ₗ action ρ hp hq a = action σ hp' hq' a ∘ₗ map f hP hQ := by
  apply LinearMap.ext
  intro z
  induction z using Submodule.Quotient.induction_on with | _ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, action_mk, map_mk, map_mk, action_mk]
  exact congrArg Quotient.mk (Subtype.ext (hf x x.property))

end Submodule.Subquotient
