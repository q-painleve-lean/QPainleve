/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Reflection
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Label.Swap
public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Map

/-!
# The lift of a label difference which swaps the two centers

Shifting a tuple of boundary centers along the coroot of `labelDifference` exchanges the two
center parameters on that ray and transforms `periodMap` by the corresponding transposition on
the relation kernel.
-/

public section

open Multiplicative TauCeti.SplitTorus

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)
    {i j : I} (h : v i = v j)

variable {R : Type*} [CommRing R] (z : I → Rˣ)

local notation "α" => labelDifference v h

variable [DecidableEq I]

/-- This particular lift simply exchanges the two labeled values. -/
theorem shiftCenters_labelDifference :
    shiftCenters (periodMap v z (ofAdd α)) (α).val z = z ∘ Equiv.swap i j := by
  rw [periodMap_labelDifference, labelDifference_val]
  by_cases hij : i = j
  · subst j
    simp
  funext k
  by_cases hi : k = i
  · subst k
    simp [hij]
  by_cases hj : k = j
  · subst k
    simp [hi]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

variable [Nonempty (Module.Basis (Fin 2) ℤ N)] (hne : i ≠ j)

theorem periodMap_swap (x : (Fintype.linearCombination ℤ v).ker) :
    periodMap v (z ∘ Equiv.swap i j) (ofAdd x) =
      periodMap v z (ofAdd
        (relationReflection v (labelDifference_mem_relationRoots v h hne) x)) := by
  rw [← shiftCenters_labelDifference v h]
  exact (isCorootLift_labelDifference v h).periodMap_shift _ z x

end QPainleve.Toric
