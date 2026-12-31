/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import TauCeti.Order.Fin.Induction

/-! # Finite projective intervals in increasing flags -/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {n : ℕ}
    {F : Fin (n + 1) → Submodule R M} (hm : Monotone F)
    (hf : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc)))
    (hp : ∀ i : Fin n, Module.Projective R ((F i.succ).Subquotient (F i.castSucc)))

include hm hf hp

/-- Finite projective adjacent quotients give finite projective intervals in either order. -/
theorem finite_projective_subquotient (i j : Fin (n + 1)) :
    Module.Finite R ((F i).Subquotient (F j)) ∧
      Module.Projective R ((F i).Subquotient (F j)) := by
  rcases le_total i j with hij | hji
  · have := Subquotient.subsingleton_iff.mpr (hm hij)
    exact ⟨inferInstance, inferInstance⟩
  induction j, i, hji using Fin.le_induction_castSucc with
  | refl i =>
    have := Subquotient.subsingleton_iff.mpr (le_refl (F i))
    exact ⟨inferInstance, inferInstance⟩
  | succ j i hji ih =>
    obtain ⟨_, _⟩ := ih
    have := hf i
    have := hp i
    have h := hm (Fin.castSucc_le_succ i)
    exact ⟨finite_subquotient_trans h (hm hji), projective_subquotient_trans h (hm hji)⟩

end Submodule
