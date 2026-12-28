/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Step
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Interval.Basic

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
  have he (A B : Submodule R (V.Subquotient U)) :
      (I B).Subquotient (I A) ≃ₗ[R] B.Subquotient A := by
    rw [intermediate_def, intermediate_def]
    exact quotientSubquotientEquiv A B
  have h₀ : I ⊥ = U := by rw [intermediate_bot, inf_eq_right.mpr hu]
  have h₁ : I ⊤ = V := intermediate_top V U
  have e := he ⊥ P.toSubmodule
  have f := he P.toSubmodule ⊤
  rw [h₀] at e
  rw [h₁] at f
  let e' := e.trans (quotEquivOfEqBot _ (by simp))
  let f' := f.trans (subquotientEquivOfEqTop _ rfl)
  obtain ⟨hl, hr⟩ := HasScalarSteps.iff_apply.mp h
  refine ⟨⟨?_, Module.Finite.equiv e'.symm, Projective.of_equiv e'.symm, ?_, ?_⟩,
    ⟨?_, Module.Finite.equiv f'.symm, Projective.of_equiv f'.symm, ?_, ?_⟩⟩
  · exact h₀.ge.trans (intermediate_le_intermediate_iff.mpr bot_le)
  · rw [rankAtStalk_eq_of_equiv e']
    exact P.rankAtStalk_toSubmodule hd
  · have hh := (scalar_intermediate_iff T hv hb a ⊥ P.toSubmodule).mpr
      (fun x hx ↦ (mem_bot ..).mpr (sub_eq_zero.mpr (hl x hx)))
    rwa [h₀] at hh
  · exact (intermediate_le_intermediate_iff.mpr le_top).trans h₁.le
  · rw [rankAtStalk_eq_of_equiv f']
    exact P.rankAtStalk_eq
  · have hh := (scalar_intermediate_iff T hv hb b P.toSubmodule ⊤).mpr (fun x _ ↦ hr x)
    rwa [h₁] at hh

end Subquotient

end Submodule
