/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-! # Intertwiners of representations of twisted monoid algebras -/

public section

namespace TauCeti.TwistedMonoidAlgebra

variable {R G M N : Type*} [CommSemiring R] [Monoid G] {α : G → G → Rˣ} [IsFactorSet α]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- A linear map intertwines two representations precisely when it intertwines
the operators of the monoid elements. -/
theorem semiconj_iff_of (ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M)
    (σ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R N) (e : M →ₗ[R] N) :
    (∀ a, Function.Semiconj e (ρ a) (σ a)) ↔ ∀ g, Function.Semiconj e (ρ (of g)) (σ (of g)) := by
  refine ⟨fun h g ↦ h (of g), fun h a x ↦ ?_⟩
  have he : e ∘ₗ ρ.toLinearMap.flip x = σ.toLinearMap.flip (e x) := by
    apply (basis R G α).ext
    intro g
    rw [basis_apply]
    exact h g x
  exact LinearMap.congr_fun he a

end TauCeti.TwistedMonoidAlgebra
