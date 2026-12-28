/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.Interval
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Basic

/-! # Two scalar stages inside a larger filtration -/

public noncomputable section

open Module Module.Grassmannian Function
open scoped Module.Grassmannian

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U L V : Submodule R M} (hl : L ≤ V) (hu : U ≤ L)

variable {T : End R M} (hv : V ≤ V.comap T) (hb : U ≤ U.comap T)
    {s : ℕ} [Module.Finite R (V.Subquotient L)] [Projective R (V.Subquotient L)]
    (hs : ∀ x, rankAtStalk (R := R) (V.Subquotient L) x = s)

local notation "D" => Subquotient.map T hv hb

include hl in
/-- The incidence equations on an interval quotient can be checked
on the three original submodules, for arbitrary scalars. -/
theorem middle_hasScalarSteps_iff (a b : R) :
    (middle hu hs).HasScalarSteps D a b ↔
      (∀ x ∈ L, T x - a • x ∈ U) ∧ (∀ x ∈ V, T x - b • x ∈ L) := by
  let B := (middle hu hs).toSubmodule
  have he : intermediate V U B = L := intermediate_middle hl hu hs
  have he₁ := scalar_intermediate_iff T hv hb a ⊥ B
  have he₂ := scalar_intermediate_iff T hv hb b B ⊤
  rw [intermediate_bot, inf_eq_right.mpr (hu.trans hl), he] at he₁
  rw [intermediate_top, he] at he₂
  rw [HasScalarSteps.iff_apply, he₁, he₂]
  simp only [B, mem_bot, sub_eq_zero, mem_top, forall_true_left]

end Submodule.Subquotient
