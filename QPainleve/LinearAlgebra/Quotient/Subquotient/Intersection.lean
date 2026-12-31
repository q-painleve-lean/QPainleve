/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map

/-! # Naturality and presentations of the second isomorphism theorem -/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q S : Submodule R M} (h : Q ≤ P) (hs : P ≤ Q ⊔ S)

local notation "e" => infSubquotientEquivOfLeSup h hs

/-- A semilinear map of pairs of submodules commutes with the intersection comparison
if it also takes the restricted pair to the restricted pair. -/
theorem infSubquotientEquivOfLeSup_mapₛₗ {T N : Type*} [Ring T] [AddCommGroup N] [Module T N]
    {σ : R →+* T} {P' Q' S' : Submodule T N}
    (h' : Q' ≤ P') (hs' : P' ≤ Q' ⊔ S') (f : M →ₛₗ[σ] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (hp' : P ⊓ S ≤ (P' ⊓ S').comap f) (hq' : Q ⊓ S ≤ (Q' ⊓ S').comap f)
    (x : (P ⊓ S).Subquotient (Q ⊓ S)) :
    infSubquotientEquivOfLeSup h' hs' (Subquotient.mapₛₗ f hp' hq' x) =
      Subquotient.mapₛₗ f hp hq (e x) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  rw [Subquotient.mapₛₗ_mk, infSubquotientEquivOfLeSup_apply_mk,
    infSubquotientEquivOfLeSup_apply_mk, Subquotient.mapₛₗ_mk]
  rfl

/-- The linear specialization for `Subquotient.map`. -/
theorem infSubquotientEquivOfLeSup_map {N : Type*} [AddCommGroup N] [Module R N]
    {P' Q' S' : Submodule R N}
    (h' : Q' ≤ P') (hs' : P' ≤ Q' ⊔ S') (f : M →ₗ[R] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (hp' : P ⊓ S ≤ (P' ⊓ S').comap f) (hq' : Q ⊓ S ≤ (Q' ⊓ S').comap f)
    (x : (P ⊓ S).Subquotient (Q ⊓ S)) :
    infSubquotientEquivOfLeSup h' hs' (Subquotient.map f hp' hq' x) =
      Subquotient.map f hp hq (e x) := by
  simpa only [Subquotient.mapₛₗ_eq_map] using
    infSubquotientEquivOfLeSup_mapₛₗ h hs h' hs' f hp hq hp' hq' x

variable {H K : Submodule R M} (hH : H = P ⊓ S) (hK : K = Q ⊓ S)

/-- The comparison for a subquotient whose endpoints are given by
intersection formulas. This allows different presentations of the same
common denominator on the two sides of a modification. -/
noncomputable def subquotientEquivOfInf : H.Subquotient K ≃ₗ[R] P.Subquotient Q :=
  (subquotientEquivOfEq _ _ _ _ hK hH).trans (e)

local notation "E" => subquotientEquivOfInf h hs hH hK

@[simp] theorem subquotientEquivOfInf_rfl :
    subquotientEquivOfInf h hs rfl rfl = e := by
  simp only [subquotientEquivOfInf, subquotientEquivOfEq_refl, LinearEquiv.refl_trans]

@[simp] theorem subquotientEquivOfInf_mk (x : H) :
    E (Quotient.mk x) = Quotient.mk (inclusion (hH.le.trans inf_le_left) x) := by
  subst H K
  rw [subquotientEquivOfInf_rfl, infSubquotientEquivOfLeSup_apply_mk]

@[simp] theorem subquotientEquivOfInf_symm_mk (x : H) :
    (E).symm (Quotient.mk (inclusion (hH.le.trans inf_le_left) x)) = Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (subquotientEquivOfInf_mk h hs hH hK x).symm

end Submodule
