/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Character.Basic
public import QPainleve.Algebra.MonoidAlgebra.Twisted.Coboundary.BaseChange

/-! # Scalar extension of character actions -/

public noncomputable section

namespace TauCeti.TwistedMonoidAlgebra

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Monoid G]
    {α : G → G → Rˣ} {α' : G → G → Sˣ} [IsFactorSet α] [IsFactorSet α']
    [Algebra R S] (ha : ∀ a b, algebraMap R S (α a b : R) = (α' a b : S))
    {M : Type*} [AddCommMonoid M] [Module R M] (ρ : twistedMonoidAlgebra R G α →ₐ[R] Module.End R M)

local notation "φ" => Units.map (algebraMap R S : R →* S)

/-- Scalar extension commutes with twisting a representation by a character. -/
theorem baseChangeAction_comp_characterAction (γ : G →* Rˣ) :
    baseChangeAction ha (ρ.comp (characterAction α γ).toAlgHom) =
      (baseChangeAction ha ρ).comp (characterAction α' ((φ).comp γ)).toAlgHom := by
  rw [characterAction_eq_equivOfCoboundary, characterAction_eq_equivOfCoboundary]
  exact baseChangeAction_comp_equivOfCoboundary ha ha ρ γ (fun g h ↦ by rw [map_mul γ])

end TauCeti.TwistedMonoidAlgebra
