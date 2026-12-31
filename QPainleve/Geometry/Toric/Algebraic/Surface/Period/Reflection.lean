/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Reflection
public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Shift
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Period.Localization

/-!
# Lifting a reflection of relations to the torus of labelled centers

An integral reflection on the relation lattice lifts via a coroot shift on the torus of labelled
boundary centers to an involution that intertwines `periodMap` with the reflection and preserves
admissibility whenever the distinguished relation is fixed.
-/

public section

open Multiplicative TauCeti.SplitTorus QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)
    [hN : Nonempty (Module.Basis (Fin 2) ℤ N)]

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

variable {α d : LinearMap.ker (Fintype.linearCombination ℤ v)} {l : I → ℤ}

namespace IsCorootLift

variable {v} (hl : IsCorootLift v α l)
variable (hα : α ∈ relationRoots v)
    {R : Type*} [CommRing R] (t : I → Rˣ)

local notation "b₀" => Classical.choice hN
local notation "s" => relationReflection v hα
local notation "zα" => periodMap v t (ofAdd α)
local notation "t'" => shiftCenters (zα) l t

include hl

theorem periodMap_shift (x : K) :
    periodMap v (t') (ofAdd x) = periodMap v t (ofAdd (s x)) := by
  rw [shiftCenters_def, periodMap_zpow_mul, (isCorootLift_iff v b₀).mp hl,
    neg_neg,
    relationReflection_apply v hα b₀, ofAdd_add, map_mul, ofAdd_zsmul, map_zpow]

include hα in
theorem involutive :
    Function.Involutive (fun u : I → Rˣ ↦ shiftCenters (periodMap v u (ofAdd α)) l u) := by
  apply involutive_shiftCenters_periodMap
  rw [(isCorootLift_iff v b₀).mp hl, relationIntersectionForm_self, neg_neg,
    (mem_relationRoots_iff v b₀ α).mp hα]

theorem admissible_iff (hd : s d = d) {r : Set K} :
    Admissible d r (periodMap v (t')) ↔ Admissible d (s '' r) (periodMap v t) := by
  have he := admissible_image_iff (d := d) (roots := r) (f := (s)) (b := periodMap v t)
    (a := periodMap v (t')) (fun x ↦ (hl.periodMap_shift hα t x).symm)
  rw [hd] at he
  exact he.symm

end IsCorootLift

end QPainleve.Toric
