/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Intersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Roots

/-!
# Pairing with a difference of labels on the same ray

When two labels `i, j` sit on the same primitive ray generator (`v i = v j`), their difference
`e_i - e_j` defines a `(-2)`-root `labelDifference` in the relation kernel. This file computes
its intersection pairing, polar bilinear pairing, and canonical coroot lift.
-/

public noncomputable section

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N) {i j : I}

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

open Classical in
/-- The oriented difference of the two label vectors, as a relation. -/
def labelDifference (h : v i = v j) : K :=
  ⟨Pi.single i 1 - Pi.single j 1, by simp [LinearMap.mem_ker, h]⟩

@[simp] theorem labelDifference_val [DecidableEq I] (h : v i = v j) :
    (labelDifference v h).val = Pi.single i 1 - Pi.single j 1 := by
  rw [labelDifference]
  congr!

theorem labelDifference_mem_sameRayRoots (h : v i = v j) (hne : i ≠ j) :
    labelDifference v h ∈ sameRayRoots v := by
  classical
  exact (mem_sameRayRoots_iff v _).mpr ⟨i, j, hne, h, labelDifference_val v h⟩

variable (b : Module.Basis (Fin 2) ℤ N)

/-- The determinant terms cancel because both labels give the same row. -/
theorem relationIntersectionForm_labelDifference (h : v i = v j) (x : K) :
    relationIntersectionForm b v (labelDifference v h) x = x.val j - x.val i := by
  classical
  rw [relationIntersectionForm_apply, labelDifference_val]
  simp [Pi.single_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite,
    Finset.sum_ite_irrel, h]

/-- The factor two is for the polar form of the quadratic norm. -/
theorem polarBilin_labelDifference (h : v i = v j) (x : K) :
    (relationNorm b v).polarBilin (labelDifference v h) x = 2 * (x.val i - x.val j) := by
  rw [polarBilin_relationNorm]
  simp [relationIntersectionForm_labelDifference, mul_sub]

/-- Every radical relation is constant on the fibres of the label map. -/
theorem eq_of_mem_radical_of_eq (h : v i = v j) {d : K} (hd : d ∈ (relationNorm b v).radical) :
    d.val i = d.val j := by
  apply sub_eq_zero.mp
  rw [← relationIntersectionForm_labelDifference v b h.symm]
  exact relationIntersectionForm_eq_zero_of_mem_radical b v _ hd

theorem isCorootLift_labelDifference [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]
    (h : v i = v j) :
    IsCorootLift v (labelDifference v h) (labelDifference v h).val := by
  classical
  apply (isCorootLift_iff v (Classical.choice hN)).mpr
  intro x
  rw [relationIntersectionForm_labelDifference, labelDifference_val,
    sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, neg_sub]

end QPainleve.Toric
