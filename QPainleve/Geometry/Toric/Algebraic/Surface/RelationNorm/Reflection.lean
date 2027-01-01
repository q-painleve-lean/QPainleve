/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Intersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Roots
import Mathlib.LinearAlgebra.RootSystem.OfBilinear

/-!
# Integral reflections on the lattice of relations

Given a relation `α` with a coroot lift pairing to `2` on `α`, the associated integral reflection
`relationReflection` defines an involutive `ℤ`-linear automorphism of the kernel of the ray
charge map that preserves the radical of the relation norm.
-/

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

theorem involutive_relationReflection : Function.Involutive (relationReflection v hα) :=
  Module.involutive_reflection (pairing_self v hα)

@[simp] theorem relationReflection_apply_apply (x : K) : s (s x) = x :=
  involutive_relationReflection v hα x

@[simp] theorem relationIntersectionForm_reflection (x y : K) :
    relationIntersectionForm b v (s x) (s y) = relationIntersectionForm b v x y := by
  rw [relationIntersectionForm_eq (Classical.choice hN) v b]
  have he : B α α = -2 := by
    rw [relationIntersectionForm_self, (mem_relationRoots_iff v _ _).mp hα]
  have hr := LinearMap.IsReflective.of_dvd_two (B) (x := α) (by rw [he]; simp)
  have hc : LinearMap.IsReflective.coroot (B) hr = -(B) α := by
    ext z
    have h := LinearMap.IsReflective.apply_self_mul_coroot_apply (B) hr (y := z)
    rw [he] at h
    rw [LinearMap.neg_apply]
    omega
  have hs : Module.reflection (LinearMap.IsReflective.coroot_apply_self (B) hr) = s := by
    apply LinearEquiv.ext
    intro z
    rw [Module.reflection_apply, hc, LinearMap.neg_apply, neg_smul, sub_neg_eq_add,
      relationReflection_apply v hα (Classical.choice hN)]
  rw [← hs]
  exact LinearMap.IsReflective.isOrthogonal_reflection (B) hr
    (LinearMap.BilinForm.isSymm_iff.mp (isSymm_relationIntersectionForm (Classical.choice hN) v))
    x y

@[simp high] theorem relationNorm_reflection (x : K) :
    relationNorm b v (s x) = relationNorm b v x := by
  simpa only [relationIntersectionForm_self, neg_inj] using
    relationIntersectionForm_reflection v hα b x x

include b in
theorem relationReflection_of_mem_radical {d : K} (hd : d ∈ (relationNorm b v).radical) :
    s d = d := by
  rw [relationReflection_apply v hα b,
    relationIntersectionForm_eq_zero_of_mem_radical b v _ hd, zero_smul, add_zero]

@[simp] theorem relationReflection_mem_roots_iff (x : K) :
    s x ∈ relationRoots v ↔ x ∈ relationRoots v := by
  simp only [mem_relationRoots_iff v (Classical.choice hN), relationNorm_reflection]

@[simp] theorem relationReflection_image_roots :
    s '' relationRoots v = relationRoots v := by
  have he : s ⁻¹' relationRoots v = relationRoots v :=
    Set.ext (relationReflection_mem_roots_iff v hα)
  simpa only [he] using Set.image_preimage_eq (relationRoots v) (s).surjective

end QPainleve.Toric
