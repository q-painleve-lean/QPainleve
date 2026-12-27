/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm

/-!
# Roots of a family of rays

The norm of a relation can be computed in any integral basis. The set of
norm-two relations therefore needs no choice of basis or orientation.
-/

public section

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)

/-- Relations of norm two in an integral plane lattice. -/
def relationRoots : Set (Fintype.linearCombination ℤ v).ker :=
  {x | ∃ b : Module.Basis (Fin 2) ℤ N, relationNorm b v x = 2}

/-- Any basis computes the intrinsic root set, even after reversing orientation. -/
theorem mem_relationRoots_iff (b : Module.Basis (Fin 2) ℤ N)
    (x : (Fintype.linearCombination ℤ v).ker) :
    x ∈ relationRoots v ↔ relationNorm b v x = 2 := by
  refine ⟨?_, fun h ↦ ⟨b, h⟩⟩
  rintro ⟨c, hc⟩
  rwa [relationNorm_eq b v c] at hc

@[simp] theorem zero_notMem_relationRoots : 0 ∉ relationRoots v := by
  rintro ⟨b, hb⟩
  simp at hb

end QPainleve.Toric
