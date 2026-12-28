/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.EigenOrbit.Basic
public import QPainleve.Algebra.QuantumTorus.Intertwiner
import QPainleve.Algebra.QuantumTorus.OperatorAction
import QPainleve.LinearAlgebra.End.FinsuppSeparation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Algebra.Group.Action.Pow

/-! # Maps into an orbit of eigenlines

The functional reading the zeroth coordinate must be an eigenfunctional
whose translates on each vector have finite support. No bound uniform in
the vector is required.
-/

public noncomputable section

open Module Finsupp TauCeti

namespace QPainleve.IntegralTorus.eigenOrbit

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q a : Rˣ} (p : Operators q (Module.End R M)) (l : Dual R M)

/-- Pointwise finiteness of the support of the translated functional. -/
def HasFiniteTranslates : Prop :=
  ∀ x : M, (Function.support fun j : ℤ ↦ l (p.F ^ (-j) • x)).Finite

theorem hasFiniteTranslates_iff :
    HasFiniteTranslates p l ↔ ∀ x : M, (Function.support fun j : ℤ ↦ l (p.F ^ (-j) • x)).Finite :=
  by rfl

variable {p l}

/-- All translates of a functional, with signs chosen so F raises the index. -/
def toOrbit (h : HasFiniteTranslates p l) : M →ₗ[R] (ℤ →₀ R) where
  toFun x := ofSupportFinite _ ((hasFiniteTranslates_iff p l).mp h x)
  map_add' x y := by
    ext j
    change l (p.F ^ (-j) • (x + y)) = l (p.F ^ (-j) • x) + l (p.F ^ (-j) • y)
    rw [smul_add, map_add]
  map_smul' c x := by
    ext j
    change l ((p.F ^ (-j)).val (c • x)) = c • l ((p.F ^ (-j)).val x)
    rw [map_smul, map_smul]

@[simp] theorem toOrbit_apply (h : HasFiniteTranslates p l) (x : M) (j : ℤ) :
    toOrbit h x j = l (p.F ^ (-j) • x) := by rfl

/-- Translation of an eigenfunctional intertwines the full torus actions. -/
theorem semiconj_toOrbit (h : HasFiniteTranslates p l)
    (hl : ∀ x, l (p.X • x) = (a : R) * l x) :
    ∀ z, Function.Semiconj (toOrbit h) (p.lift z) ((eigenOrbit q a).lift z) := by
  apply (Operators.semiconj_lift_iff _ _ _).mpr
  constructor
  · intro x
    ext j
    rw [toOrbit_apply, p.F_zpow_X, map_smul, hl, X_apply, toOrbit_apply, Units.val_mul,
      smul_eq_mul, mul_assoc]
  · intro x
    ext j
    rw [F_apply, toOrbit_apply, toOrbit_apply, ← mul_smul, ← zpow_add_one,
      neg_sub, sub_eq_neg_add]

/-- Every coordinate is reconstructed from coordinate zero by a negative translate. -/
theorem apply_eq_translate_at_zero {f : M →ₗ[R] (ℤ →₀ R)}
    (hf : ∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z)) (x : M) (j : ℤ) :
    f x j = f (p.F ^ (-j) • x) 0 := by
  rw [apply_zpow_smul ((Operators.semiconj_lift_iff _ _ _).mp hf).2, F_zpow_apply, zero_sub,
    neg_neg]

/-- The value at zero is the only datum needed to specify a torus map into an orbit. -/
def toOrbitEquiv (a : Rˣ) (p : Operators q (Module.End R M)) :
    {f : M →ₗ[R] (ℤ →₀ R) // ∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z)} ≃
      {l : Dual R M // (∀ x, l (p.X • x) = (a : R) * l x) ∧ HasFiniteTranslates p l} where
  toFun f := ⟨(FunLike.evalLinearMap R (ℤ →₀ R) 0).comp f.val, by
    constructor
    · intro x
      change f.val (p.X • x) 0 = (a : R) * f.val x 0
      rw [((Operators.semiconj_lift_iff _ _ _).mp f.prop).1, X_apply, neg_zero, zpow_zero,
        one_mul]
    · rw [hasFiniteTranslates_iff]
      intro x
      change (Function.support fun j : ℤ ↦ f.val (p.F ^ (-j) • x) 0).Finite
      simp only [← apply_eq_translate_at_zero f.prop]
      exact (f.val x).hasFiniteSupport⟩
  invFun l := ⟨toOrbit l.prop.2, semiconj_toOrbit l.prop.2 l.prop.1⟩
  left_inv f := by
    apply Subtype.ext
    ext x j
    exact (apply_eq_translate_at_zero f.prop x j).symm
  right_inv l := by
    apply Subtype.ext
    ext x
    change toOrbit l.prop.2 x 0 = l.val x
    simp

@[simp] theorem toOrbitEquiv_apply (f) (x : M) :
    (toOrbitEquiv a p f).val x = f.val x 0 := by rfl

@[simp] theorem toOrbitEquiv_symm_apply (l) :
    ((toOrbitEquiv a p).symm l).val = toOrbit l.prop.2 := by rfl

section Surjectivity

/-- When orbit weights have pairwise unit differences, surjectivity of
an equivariant map into an orbit is detected at position zero alone. -/
theorem surjective_iff_surjective_eval_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q a : Rˣ} {p : Operators q (Module.End R M)} {f : M →ₗ[R] (ℤ →₀ R)}
    (hf : ∀ z, Function.Semiconj f (p.lift z) ((eigenOrbit q a).lift z))
    (hq : Pairwise fun i j : ℤ ↦ IsUnit ((↑(q ^ (-i)) : R) - ↑(q ^ (-j)))) :
    Function.Surjective f ↔ Function.Surjective fun x ↦ f x 0 := by
  constructor
  · exact fun hs ↦ (Finsupp.apply_surjective 0).comp hs
  · intro hs
    have he := ((Operators.semiconj_lift_iff _ _ _).mp hf).1
    apply End.surjective_finsupp_of_separated (D := fun _ : Unit ↦ p.X.val)
      (c := fun _ i ↦ (↑(q ^ (-i) * a) : R))
    · intro _ j x
      exact (congrArg (fun y : ℤ →₀ R ↦ y j) (he x)).trans (X_apply q a _ _)
    · intro i k h
      refine ⟨(), ?_⟩
      rw [Units.val_mul, Units.val_mul, ← sub_mul]
      exact (hq h.symm).mul a.isUnit
    · intro i
      simp only [apply_eq_translate_at_zero hf _ i]
      exact hs.comp (MulAction.surjective (p.F ^ (-i)))

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {q a : Kˣ} {p : Operators q (Module.End K V)} {l : Dual K V}

/-- A nonzero eigenfunctional with pointwise finite support gives a
quotient orbit when q has infinite order. -/
theorem surjective_toOrbit (h : HasFiniteTranslates p l) (hq : ¬ IsOfFinOrder q)
    (hl : ∀ x, l (p.X • x) = (a : K) * l x) (hne : l ≠ 0) :
    Function.Surjective (toOrbit h) := by
  apply (surjective_iff_surjective_eval_zero (semiconj_toOrbit h hl) ?_).mpr
  · simpa using (surjective_of_ne_zero_of_finrank_eq_one (finrank_self K) hne)
  · intro i j hij
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    simpa using (injective_weights 1 hq).ne hij

end Surjectivity

end QPainleve.IntegralTorus.eigenOrbit
