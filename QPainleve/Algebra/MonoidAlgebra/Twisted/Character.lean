/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-!
# Character action on a twisted monoid algebra

Multiplying each homogeneous component by a character preserves any factor set.
-/

public noncomputable section

namespace TauCeti.TwistedMonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Monoid G] (α : G → G → Rˣ) [IsFactorSet α]

/-- Diagonal algebra automorphisms given by unit-valued characters. -/
def characterAction :
    (G →* Rˣ) →* (twistedMonoidAlgebra R G α ≃ₐ[R] twistedMonoidAlgebra R G α) :=
  MonoidHom.mk' (fun χ ↦ equivOfCoboundary α α χ (fun g h ↦ by rw [map_mul χ])) fun χ ψ ↦ by
    apply AlgEquiv.coe_toAlgHom_injective
    apply algHom_ext
    intro x
    simp [smul_smul, mul_comm]

/-- A character acts by the coboundary comparison for a fixed factor set. -/
theorem characterAction_eq_equivOfCoboundary (γ : G →* Rˣ) :
    characterAction α γ = equivOfCoboundary α α γ (fun a b ↦ by rw [map_mul γ]) := (rfl)

@[simp] theorem characterAction_of (χ : G →* Rˣ) (g : G) :
    characterAction α χ (of g) = (χ g : R) • of g := by
  simp [characterAction]

@[simp] theorem characterAction_symm_of (χ : G →* Rˣ) (g : G) :
    (characterAction α χ).symm (of g) = ((χ g)⁻¹ : Rˣ).val • of g := by
  rw [← AlgEquiv.aut_inv, ← map_inv, characterAction_of]
  rfl

end TauCeti.TwistedMonoidAlgebra
