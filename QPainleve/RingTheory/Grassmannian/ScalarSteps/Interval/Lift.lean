/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Step
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Interval.Basic
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Intermediate

/-! # Lifting two scalar factors from the Grassmannian -/

public section

open Module Grassmannian
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

namespace Subquotient

variable (hu : U ≤ V) (hv : V ≤ V.comap T) (hb : U ≤ U.comap T)
    [Module.Finite R (V.Subquotient U)] [Projective R (V.Subquotient U)]
    (hd : ∀ x, rankAtStalk (R := R) (V.Subquotient U) x = s + r)

local notation "I" => intermediate V U

include hu hd in
/-- Each incidence solution of the expected corank lifts to a pair of
scalar steps of the prescribed ranks in the ambient module. -/
theorem isScalarStep_intermediate {P : G(s, V.Subquotient U; R)}
    (h : P.HasScalarSteps (Subquotient.map T hv hb) a b) :
    IsScalarStep T a r U (I P.toSubmodule) ∧ IsScalarStep T b s (I P.toSubmodule) V := by
  let e := quotEquivOfEqBot ((⊥ : Submodule R (V.Subquotient U)).comap P.toSubmodule.subtype)
    (by simp)
  let e' := subquotientEquivOfEqTop P.toSubmodule rfl
  obtain ⟨hl, hr⟩ := HasScalarSteps.iff_apply.mp h
  have H : IsScalarFlag (Subquotient.map T hv hb) ![a, b] ![r, s] ⊥ ⊤ ![⊥, P.toSubmodule, ⊤] := by
    refine isScalarFlag_iff_forall_step.mpr ⟨rfl, rfl, ?_⟩
    intro i
    fin_cases i
    · refine ⟨bot_le, Module.Finite.equiv e.symm, Projective.of_equiv e.symm, ?_, ?_⟩
      · erw [rankAtStalk_eq_of_equiv e]
        exact P.rankAtStalk_toSubmodule hd
      · exact fun x hx ↦ (mem_bot ..).mpr (sub_eq_zero.mpr (hl x hx))
    · refine ⟨le_top, Module.Finite.equiv e'.symm, Projective.of_equiv e'.symm, ?_, ?_⟩
      · erw [rankAtStalk_eq_of_equiv e']
        exact P.rankAtStalk_eq
      · exact fun x _ ↦ hr x
  have hf := (isScalarFlag_intermediate_iff hu T hv hb _ _ _).mpr H
  have he : IsScalarStep T a r (I ⊥) (I P.toSubmodule) ∧
      IsScalarStep T b s (I P.toSubmodule) (I ⊤) := hf.adjacent (i := 0) (j := 1) rfl
  rwa [intermediate_bot, inf_eq_right.mpr hu, intermediate_top] at he

end Subquotient

end Submodule
