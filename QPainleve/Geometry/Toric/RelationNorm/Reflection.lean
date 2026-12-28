/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.Intersection
public import QPainleve.Geometry.Toric.RelationNorm.Roots
public import Mathlib.LinearAlgebra.Reflection

/-! # Integral reflections on the lattice of relations -/

public noncomputable section

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)
    [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)
local notation "B" => relationIntersectionForm (Classical.choice hN) v

variable {α : LinearMap.ker (Fintype.linearCombination ℤ v)} (hα : α ∈ relationRoots v)

include hα in
private theorem pairing_self : (-(B) α) α = 2 := by
  rw [LinearMap.neg_apply, relationIntersectionForm_self, neg_neg]
  exact (mem_relationRoots_iff v _ _).mp hα

/-- Reflection in a norm-two relation, using the negative self-intersection convention. -/
def relationReflection : K ≃ₗ[ℤ] K :=
  Module.reflection (pairing_self v hα)

local notation "s" => relationReflection v hα

variable (b : Module.Basis (Fin 2) ℤ N)

theorem relationReflection_apply (x : K) :
    s x = x + relationIntersectionForm b v α x • α := by
  rw [relationReflection, Module.reflection_apply, LinearMap.neg_apply,
    relationIntersectionForm_eq b v, neg_smul, sub_neg_eq_add]

@[simp] theorem relationReflection_self : s α = -α :=
  Module.reflection_apply_self (pairing_self v hα)

@[simp] theorem relationReflection_symm : (s).symm = s :=
  Module.reflection_symm (pairing_self v hα)

theorem relationReflection_involutive : Function.Involutive (s) :=
  Module.involutive_reflection (pairing_self v hα)

@[simp] theorem relationIntersectionForm_reflection (x y : K) :
    relationIntersectionForm b v (s x) (s y) = relationIntersectionForm b v x y := by
  rw [relationReflection_apply v hα b, relationReflection_apply v hα b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    relationIntersectionForm_self, (mem_relationRoots_iff v b _).mp hα,
    (isSymm_relationIntersectionForm b v).eq x α]
  ring

theorem relationNorm_reflection (x : K) : relationNorm b v (s x) = relationNorm b v x := by
  simpa only [relationIntersectionForm_self, neg_inj] using
    relationIntersectionForm_reflection v hα b x x

include b in
theorem relationReflection_of_mem_radical {d : K} (hd : d ∈ (relationNorm b v).radical) :
    s d = d := by
  rw [radical_relationNorm, LinearMap.mem_ker] at hd
  rw [relationReflection_apply v hα b, (isSymm_relationIntersectionForm b v).eq, hd]
  simp

@[simp] theorem relationReflection_mem_roots_iff (x : K) :
    s x ∈ relationRoots v ↔ x ∈ relationRoots v := by
  simp only [mem_relationRoots_iff v (Classical.choice hN), relationNorm_reflection]

@[simp] theorem relationReflection_image_roots :
    s '' relationRoots v = relationRoots v := by
  have he : s ⁻¹' relationRoots v = relationRoots v :=
    Set.ext (relationReflection_mem_roots_iff v hα)
  simpa only [he] using Set.image_preimage_eq (relationRoots v) (s).surjective

end QPainleve.Toric
