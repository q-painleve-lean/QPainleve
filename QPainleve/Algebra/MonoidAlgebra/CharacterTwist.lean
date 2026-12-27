/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-! # Faithfulness of the character action on a monoid algebra -/

public section

namespace AddMonoidAlgebra

/-- Each basis monomial detects the value of the twisting character at its exponent. -/
theorem charTwist_injective {R M : Type*} [CommSemiring R] [AddMonoid M] :
    Function.Injective (charTwist (R := R) (M := M)) := by
  intro χ ψ h
  apply MonoidHom.ext
  intro m
  apply Units.ext
  have he : charTwist χ (single m.toAdd 1) = charTwist ψ (single m.toAdd 1) :=
    DFunLike.congr_fun h (single m.toAdd 1)
  rw [charTwist_single, charTwist_single, mul_one, mul_one] at he
  exact single_right_inj.mp he

/-- Forgetting the inverse of a twist amounts to forgetting that the values are units. -/
theorem charTwist_toAlgHom {R M : Type*} [CommSemiring R] [AddMonoid M]
    (χ : Multiplicative M →* Rˣ) :
    (charTwist χ).toAlgHom = charTwistAlgHom ((Units.coeHom R).comp χ) := by
  apply AlgHom.ext
  intro x
  ext m
  rw [AlgEquiv.coe_toAlgHom, coeff_charTwist, coeff_charTwistAlgHom]
  rfl

end AddMonoidAlgebra
