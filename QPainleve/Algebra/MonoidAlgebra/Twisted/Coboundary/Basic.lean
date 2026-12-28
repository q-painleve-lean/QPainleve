/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic

/-! # Coboundary comparisons of twisted monoid algebras -/

public noncomputable section

namespace TauCeti.TwistedMonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Monoid G] (α : G → G → Rˣ) [IsFactorSet α]

/-- The inverse comparison rescales the homogeneous generators by the inverse cochain. -/
@[simp] theorem equivOfCoboundary_symm_of (β : G → G → Rˣ) [IsFactorSet β] (c : G → Rˣ)
    (hc : ∀ g h, β g h * c (g * h) = α g h * (c g * c h)) (g : G) :
    (equivOfCoboundary α β c hc).symm (of g) = ((c g)⁻¹ : Rˣ).val • of g := by
  rw [AlgEquiv.symm_apply_eq, map_smul, equivOfCoboundary_of, smul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

end TauCeti.TwistedMonoidAlgebra
