/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair.Basic
import QPainleve.RingTheory.Pure.Basic
import TauCeti.RingTheory.Flat.Pi

/-! # Intersections of two submodules spanning the ambient module -/

public section

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {P Q : Submodule R M}
    (h : P ⊔ Q = ⊤)

include h

private theorem surjective_pi_mkQ_cond :
    Function.Surjective (LinearMap.pi fun i : Bool ↦ (cond i P Q).mkQ) :=
  (surjective_pi_mkQ_iff_of_pair (fun i ↦ cond i P Q) (show true ≠ false by decide)
    (by intro i hi hj; cases i <;> contradiction)).mpr h

/-- If two submodules span, the image of their intersection is the
intersection of their images after arbitrary extension of scalars. -/
theorem baseChange_inf_of_sup_eq_top (S : Type*) [Ring S] [Algebra R S] :
    (P ⊓ Q).baseChange S = P.baseChange S ⊓ Q.baseChange S := by
  simpa only [iInf_bool_eq, Bool.cond_true, Bool.cond_false] using
    baseChange_iInf_of_surjective_pi_mkQ S _ (surjective_pi_mkQ_cond h)

/-- Flatness of the two quotients makes the intersection a pure submodule
when the two submodules span. -/
theorem isPure_inf_of_sup_eq_top [Module.Flat R (M ⧸ P)] [Module.Flat R (M ⧸ Q)] :
    (P ⊓ Q).subtype.IsPure := by
  have (i : Bool) : Module.Flat R (M ⧸ (cond i P Q)) := by
    cases i <;> simp only [Bool.cond_true, Bool.cond_false] <;> infer_instance
  rw [← show (⨅ i : Bool, cond i P Q) = P ⊓ Q by rw [iInf_bool_eq]; rfl]
  exact isPure_iInf_of_surjective_pi_mkQ (surjective_pi_mkQ_cond h)

end Submodule
