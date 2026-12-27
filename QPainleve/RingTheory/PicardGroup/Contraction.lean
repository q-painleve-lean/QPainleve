/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Evaluation of endomorphism tensors on an invertible module
-/

public section

open TensorProduct

namespace Module.Invertible

variable {R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L] [Module.Invertible R L]

/-- An endomorphism tensor acts by the scalar obtained by contraction. -/
theorem dualTensorHom_apply_eq_linearEquiv_smul (z : Dual R L ⊗[R] L) (x : L) :
    dualTensorHom R L L z x = linearEquiv R L z • x := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', add_smul]
  | tmul ξ y => rw [dualTensorHom_apply, linearEquiv_tmul, apply_smul_comm]

end Module.Invertible
