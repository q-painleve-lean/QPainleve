/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Logic.Equiv.Set
public import TauCeti.Data.Fin.Tuple.Basic

/-! # The two labelled positions of a pair -/

public section

namespace Set

variable {ι : Type*} {a b : ι}

/-- Enumerate two distinct labels in the supplied order. -/
@[expose] noncomputable def pairIndex (hab : a ≠ b) : Fin 2 ≃ ({a, b} : Set ι) :=
  let e := Function.Embedding.embFinTwo hab
  (Equiv.ofInjective e e.injective).trans (equivOfEq (Fin.range_fin_two e))

@[simp] theorem pairIndex_zero (hab : a ≠ b) : (pairIndex hab 0).val = a := by rfl

@[simp] theorem pairIndex_one (hab : a ≠ b) : (pairIndex hab 1).val = b := by rfl

@[simp] theorem pairIndex_symm_left (hab : a ≠ b) (h : a ∈ ({a, b} : Set ι)) :
    (pairIndex hab).symm ⟨a, h⟩ = 0 := by
  apply (pairIndex hab).symm_apply_eq.mpr
  exact Subtype.ext (pairIndex_zero hab).symm

@[simp] theorem pairIndex_symm_right (hab : a ≠ b) (h : b ∈ ({a, b} : Set ι)) :
    (pairIndex hab).symm ⟨b, h⟩ = 1 := by
  apply (pairIndex hab).symm_apply_eq.mpr
  exact Subtype.ext (pairIndex_one hab).symm

end Set
