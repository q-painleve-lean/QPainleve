/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
import TauCeti.LinearAlgebra.Submodule.EqOn
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import QPainleve.Algebra.Group.Action.Pow

/-! # Intertwiners of integral quantum torus actions -/

public section

open scoped Pointwise
open Module TauCeti

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {q : Rˣ}
    (p : Operators q (Module.End R M)) (r : Operators q (Module.End R N))

/-- Commutation with the two operators tests equivariance for the entire torus. -/
theorem semiconj_lift_iff (e : M →ₗ[R] N) :
    (∀ z, Function.Semiconj e (p.lift z) (r.lift z)) ↔
      (∀ x, e (p.X • x) = r.X • e x) ∧ (∀ x, e (p.F • x) = r.F • e x) := by
  constructor
  · intro h
    constructor
    · intro x
      change e (p.X.val x) = r.X.val (e x)
      rw [← operators_lift p, ← operators_lift r, operators_X, operators_X,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h _ x]
    · intro x
      change e (p.F.val x) = r.F.val (e x)
      rw [← operators_lift p, ← operators_lift r, operators_F, operators_F, h _ x]
  · rintro ⟨hx, hf⟩
    apply (TwistedMonoidAlgebra.semiconj_iff_of _ _ e).mpr
    intro m x
    suffices h : e (p.lift (Z q m.toAdd) x) = r.lift (Z q m.toAdd) (e x) by
      simpa only [Z_def, ofAdd_toAdd] using h
    rw [lift_Z, lift_Z, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    congr 1
    change e ((p.X ^ m.toAdd.1 * p.F ^ m.toAdd.2) • x) =
      (r.X ^ m.toAdd.1 * r.F ^ m.toAdd.2) • e x
    exact MulAction.apply_ordered_smul hx hf _ _ _

/-- For maps commuting with the shift it suffices to check coordinate compatibility
on a submodule whose translates span. -/
theorem semiconj_lift_iff_of_iSup_zpow_smul_eq_top {H : Submodule R M}
    (ht : ⨆ i : ℤ, p.F ^ i • H = ⊤) (g : M →ₗ[R] N)
    (hf : ∀ x, g (p.F • x) = r.F • g x) :
    (∀ z, Function.Semiconj g (p.lift z) (r.lift z)) ↔
      ∀ x ∈ H, g (p.X • x) = r.X • g x := by
  rw [semiconj_lift_iff]
  refine ⟨fun h x _ ↦ h.1 x, fun h ↦ ⟨?_, hf⟩⟩
  have he (i : ℤ) (x : M) : g (p.F ^ i • x) = r.F ^ i • g x :=
    TauCeti.apply_zpow_smul (a := p.F) (b := r.F) (f := g) hf i x
  suffices g.comp p.X.val = r.X.val.comp g from fun x ↦ DFunLike.congr_fun this x
  apply Submodule.hom_ext_of_iSup_eq_top ht
  rintro i _ ⟨x, hx, rfl⟩
  change g (p.X • p.F ^ i • x) = r.X • g (p.F ^ i • x)
  rw [p.X_F_zpow, map_smul, he, h x hx, he, r.X_F_zpow]

end QPainleve.IntegralTorus.Operators
