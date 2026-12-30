/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Int.Basic

/-! # Object properties along a functor orbit -/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    (F : C ⥤ C)

variable (K : ℤ → C) (e : ∀ m : ℤ, F.obj (K m) ≅ K (m + 1))

include e in
/-- Iteration along an orbit shifts the index for any property invariant under isomorphism. -/
theorem prop_iterate_iff_prop_add (m : ℤ) (i : ℕ) :
    P (F.obj^[i] (K m)) ↔ P (K (m + i)) := by
  suffices Nonempty (F.obj^[i] (K m) ≅ K (m + i)) from P.prop_iff_of_iso this.some
  induction i with
  | zero =>
    rw [Int.natCast_zero, Int.add_zero]
    exact ⟨Iso.refl _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', Int.natCast_succ, ← Int.add_assoc]
    exact ⟨F.mapIso ih.some ≪≫ e _⟩

end CategoryTheory.ObjectProperty
