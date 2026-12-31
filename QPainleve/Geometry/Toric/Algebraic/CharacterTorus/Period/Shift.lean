/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Period.Localization
public import QPainleve.Geometry.Toric.Algebraic.Surface.Period.Shift

/-!
# Invariance of period exclusions under integral shifts

An integral shift of boundary center parameters that is orthogonal to the distinguished relation
`d` preserves admissibility of the resulting toric period character over every commutative ring.
-/

public section

open Multiplicative TauCeti

namespace QPainleve.CharacterTorus.Period

open TauCeti.SplitTorus

variable {N I R : Type*} [AddCommGroup N] [Fintype I] [CommRing R] {v : I → N}
    {d : (Fintype.linearCombination ℤ v).ker} {roots : Set (Fintype.linearCombination ℤ v).ker}
    {h : I → ℤ}

/-- An integral shift orthogonal to the normal class preserves the exclusions over every ring. -/
theorem admissible_shiftCenters_iff (hd : h ⬝ᵥ d.val = 0) (t : I → Rˣ) :
    Admissible d roots (periodMap v (shiftCenters (periodMap v t (ofAdd d)) h t)) ↔
      Admissible d roots (periodMap v t) := by
  rw [admissible_iff_isUnit_sub, admissible_iff_isUnit_sub,
    periodMap_shiftCenters_of_orthogonal _ _ _ _ _ hd]
  exact and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦
    period_avoidance_shift_iff _ _ _ _ _

end QPainleve.CharacterTorus.Period
