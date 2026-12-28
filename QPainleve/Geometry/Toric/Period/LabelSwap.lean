/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Period.Reflection
public import QPainleve.Geometry.Toric.RelationNorm.LabelSwap
import QPainleve.Geometry.Toric.CharacterTorus.Period.Map

/-! # The lift of a label difference which swaps the two centers -/

public section

open Multiplicative TauCeti.SplitTorus

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)
    {i j : I} (h : v i = v j) (b : Module.Basis (Fin 2) ℤ N)

theorem isCorootLift_labelDifference :
    IsCorootLift v b (labelDifference v h) (labelDifference v h).val := by
  classical
  apply (isCorootLift_iff v b).mpr
  intro x
  rw [relationIntersectionForm_labelDifference, labelDifference_val,
    sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, neg_sub]

variable {R : Type*} [CommRing R] (z : I → Rˣ)

local notation "α" => labelDifference v h

theorem periodMap_labelDifference : periodMap v z (ofAdd α) = z j / z i := by
  classical
  have hm : Pi.single i (1 : ℤ) - Pi.single j 1 ∈ (Fintype.linearCombination ℤ v).ker := by
    simp [LinearMap.mem_ker, h]
  rw [show α = ⟨_, hm⟩ from Subtype.ext (labelDifference_val v h)]
  exact periodMap_sub_single v z hm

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

variable [hN : Nonempty (Module.Basis (Fin 2) ℤ N)] (hne : i ≠ j)

theorem periodMap_swap (x : (Fintype.linearCombination ℤ v).ker) :
    periodMap v (z ∘ Equiv.swap i j) (ofAdd x) =
      periodMap v z (ofAdd
        (relationReflection v (labelDifference_mem_relationRoots v h hne) x)) := by
  rw [← shiftCenters_labelDifference v h]
  exact (isCorootLift_labelDifference v h (Classical.choice hN)).periodMap_shift _ z x

end QPainleve.Toric
