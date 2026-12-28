/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Period.Localization

/-!
# Comparing sets of excluded periods

The infinite order condition on the normal period is independent of root avoidance.
-/

public section

open Multiplicative

namespace QPainleve.CharacterTorus.Period

variable {K : Type*} [AddCommGroup K] {d : K} {r s : Set K} {R : Type*} [Ring R]
    {a : Multiplicative K →* Rˣ}

/-- Forget only the exclusions not required by the smaller set. -/
theorem Admissible.mono (ha : Admissible d s a) (h : r ⊆ s) : Admissible d r a := by
  rw [admissible_iff_isUnit_sub] at ha ⊢
  exact ⟨ha.1, fun α hα ↦ ha.2 α (h hα)⟩

/-- Without root exclusions the normal period still has infinite order in
every geometric fibre. -/
theorem admissible_empty_iff :
    Admissible d ∅ a ↔ ∀ n : ℕ, 0 < n → IsUnit ((a (ofAdd d) : R) ^ n - 1) := by
  simp [admissible_iff_isUnit_sub]

/-- Passing between two sets of exclusions only tests the new roots. -/
theorem admissible_iff_of_additional_roots (ha : Admissible d r a) :
    Admissible d s a ↔
      ∀ α ∈ s \ r, ∀ n : ℤ, IsUnit ((a (ofAdd α) : R) - ↑(a (ofAdd d) ^ n)) := by
  rw [admissible_iff_isUnit_sub] at ha ⊢
  refine ⟨fun hs α hα ↦ hs.2 α hα.1, fun hr ↦ ⟨ha.1, fun α hα ↦ ?_⟩⟩
  by_cases hm : α ∈ r
  · exact ha.2 α hm
  · exact hr α ⟨hα, hm⟩

end QPainleve.CharacterTorus.Period
