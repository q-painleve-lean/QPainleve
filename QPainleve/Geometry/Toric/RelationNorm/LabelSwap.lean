/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.LabelDifference
public import QPainleve.Geometry.Toric.RelationNorm.Reflection

/-! # A root on one ray acts by exchanging the two labels -/

public noncomputable section

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N) {i j : I} (h : v i = v j)
    (hne : i ≠ j) [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

include hne in
theorem labelDifference_mem_relationRoots : labelDifference v h ∈ relationRoots v :=
  sameRayRoots_subset v (labelDifference_mem_sameRayRoots v h hne)

local notation "s" => relationReflection v (labelDifference_mem_relationRoots v h hne)

theorem relationReflection_labelDifference (x : K) :
    s x = x - (x.val i - x.val j) • labelDifference v h := by
  rw [relationReflection_apply v _ (Classical.choice hN),
    relationIntersectionForm_labelDifference, ← neg_sub (x.val i), neg_smul, ← sub_eq_add_neg]

/-- At every label the integral reflection is the plain transposition, including
when other labels lie on the same ray. -/
theorem relationReflection_labelDifference_val [DecidableEq I] (x : K) :
    (s x).val = x.val ∘ Equiv.swap i j := by
  rw [relationReflection_labelDifference v h hne]
  funext k
  by_cases hi : k = i
  · subst k
    simp [hne]
  by_cases hj : k = j
  · subst k
    simp [hne.symm]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

end QPainleve.Toric
