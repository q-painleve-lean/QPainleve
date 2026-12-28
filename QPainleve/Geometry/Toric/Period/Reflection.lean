/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.Reflection
public import QPainleve.Geometry.Toric.Period.Shift
public import QPainleve.Geometry.Toric.CharacterTorus.Period.Localization

/-! # Lifting a reflection of relations to the torus of labelled centers -/

public section

open Multiplicative TauCeti.SplitTorus QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)
    (b : Module.Basis (Fin 2) ℤ N)

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

/-- An integral lift of the negative intersection functional to label
coordinates. Such a lift is auxiliary and need not be unique. -/
def IsCorootLift (α : K) (l : I → ℤ) : Prop :=
  ∀ x : K, l ⬝ᵥ x.val = -relationIntersectionForm b v α x

variable {α d : LinearMap.ker (Fintype.linearCombination ℤ v)} {l : I → ℤ}

theorem isCorootLift_iff :
    IsCorootLift v b α l ↔ ∀ x : K, l ⬝ᵥ x.val = -relationIntersectionForm b v α x := by rfl

theorem isCorootLift_iff_of_basis (c : Module.Basis (Fin 2) ℤ N) :
    IsCorootLift v b α l ↔ IsCorootLift v c α l := by
  simp only [isCorootLift_iff, relationIntersectionForm_eq b v c]

/-- The determinant row formula is an explicit integral lift. -/
theorem exists_isCorootLift (α : K) : ∃ l, IsCorootLift v b α l := by
  classical
  refine ⟨fun j ↦ α.val j - ∑ i with chargeAngle b (v i) < chargeAngle b (v j),
    b.detDualEquiv (v i) (v j) * α.val i, fun x ↦ ?_⟩
  rw [relationIntersectionForm_apply, dotProduct, neg_add, neg_neg, ← sub_eq_add_neg]
  simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm (f := fun i j ↦ if chargeAngle b (v i) < chargeAngle b (v j)
    then b.detDualEquiv (v i) (v j) * α.val i * x.val j else 0)]

namespace IsCorootLift

variable {v b} (hl : IsCorootLift v b α l)

include hl in
theorem orthogonal (hd : d ∈ (relationNorm b v).radical) : l ⬝ᵥ d.val = 0 := by
  rw [radical_relationNorm, LinearMap.mem_ker] at hd
  rw [hl, (isSymm_relationIntersectionForm b v).eq, hd]
  rfl

variable [Nonempty (Module.Basis (Fin 2) ℤ N)] (hα : α ∈ relationRoots v)
    {R : Type*} [CommRing R] (t : I → Rˣ)

local notation "s" => relationReflection v hα
local notation "zα" => periodMap v t (ofAdd α)
local notation "t'" => shiftCenters (zα) l t

include hl

theorem periodMap_shift (x : K) :
    periodMap v (t') (ofAdd x) = periodMap v t (ofAdd (s x)) := by
  rw [shiftCenters_def, periodMap_zpow_mul, hl, neg_neg,
    relationReflection_apply v hα b, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

include hα in
theorem involutive :
    Function.Involutive (fun u : I → Rˣ ↦ shiftCenters (periodMap v u (ofAdd α)) l u) := by
  intro u
  change shiftCenters (periodMap v (shiftCenters _ _ u) _) _ _ = _
  rw [hl.periodMap_shift hα, relationReflection_self, ofAdd_neg, map_inv]
  funext i
  simp

theorem admissible_iff (hd : d ∈ (relationNorm b v).radical) {r : Set K} :
    Admissible d r (periodMap v (t')) ↔ Admissible d (s '' r) (periodMap v t) := by
  have he := admissible_image_iff (d := d) (roots := r) (f := (s)) (b := periodMap v t)
    (a := periodMap v (t')) (fun x ↦ (hl.periodMap_shift hα t x).symm)
  rw [relationReflection_of_mem_radical v hα b hd] at he
  exact he.symm

end IsCorootLift

end QPainleve.Toric
