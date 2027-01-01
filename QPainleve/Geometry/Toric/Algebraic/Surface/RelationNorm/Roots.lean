/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Basic

/-!
# Roots of a family of rays

The norm of a relation can be computed in any integral basis. The set of
norm-two relations therefore needs no choice of basis or orientation.
-/

public section

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

open Classical in
/-- Differences of two distinct labels attached to the same vector. -/
def sameRayRoots : Set K :=
  {x | ∃ i j, i ≠ j ∧ v i = v j ∧ x.val = Pi.single i 1 - Pi.single j 1}

/-- Characterization of the subset using any decision procedure for the label equality. -/
theorem mem_sameRayRoots_iff [DecidableEq I] (x : K) :
    x ∈ sameRayRoots v ↔ ∃ i j, i ≠ j ∧ v i = v j ∧ x.val = Pi.single i 1 - Pi.single j 1 := by
  rw [sameRayRoots, Set.mem_ofPred_eq]
  congr!

/-- A difference of distinct labels has a nonzero coefficient at its first label. -/
@[simp] theorem zero_notMem_sameRayRoots : 0 ∉ sameRayRoots v := by
  classical
  intro h
  obtain ⟨i, j, hij, _, e⟩ := (mem_sameRayRoots_iff v _).mp h
  exact sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne hij) e.symm

variable [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]

/-- Relations of norm two. The auxiliary basis is immaterial by `mem_relationRoots_iff`. -/
def relationRoots : Set (Fintype.linearCombination ℤ v).ker :=
  {x | relationNorm (Classical.choice hN) v x = 2}

/-- Any basis computes the intrinsic root set, even after reversing orientation. -/
theorem mem_relationRoots_iff (b : Module.Basis (Fin 2) ℤ N)
    (x : (Fintype.linearCombination ℤ v).ker) :
    x ∈ relationRoots v ↔ relationNorm b v x = 2 := by
  change relationNorm (Classical.choice hN) v x = 2 ↔ _
  rw [relationNorm_eq b v]

@[simp] theorem zero_notMem_relationRoots : 0 ∉ relationRoots v := by
  simp [relationRoots]

/-- Every label difference on a common ray has norm two. -/
theorem sameRayRoots_subset :
    sameRayRoots v ⊆ relationRoots v := by
  classical
  let b := Classical.choice hN
  intro x hx
  obtain ⟨i, j, hij, hv, he⟩ := (mem_sameRayRoots_iff v x).mp hx
  rw [mem_relationRoots_iff v b, relationNorm_apply, he]
  exact (sub_single_root_of_eq b v (chargeAngle b ∘ v) hij hv).2

end QPainleve.Toric
