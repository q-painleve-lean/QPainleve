/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Label.Difference
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Reflection
import TauCeti.LinearAlgebra.Pi.Swap

/-!
# A root on one ray acts by exchanging the two labels

For two distinct labels on the same ray, the integral reflection along `labelDifference` belongs
to the relation root system and acts on the relation kernel by transposing the two coordinates,
fixing every relation with equal entries at those two labels.
-/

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

theorem relationReflection_labelDifference_of_eq {d : K} (hd : d.val i = d.val j) : s d = d := by
  rw [relationReflection_labelDifference v h hne, hd, sub_self, zero_smul, sub_zero]

/-- At every label the integral reflection is the plain transposition, including
when other labels lie on the same ray. -/
@[simp] theorem relationReflection_labelDifference_val [DecidableEq I] (x : K) :
    (s x).val = x.val ∘ Equiv.swap i j := by
  rw [relationReflection_labelDifference v h hne]
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, labelDifference_val]
  rw [← TauCeti.sub_comp_swap, sub_sub_cancel]

end QPainleve.Toric
