/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.Algebra.Module.Equiv.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.Logic.Predicate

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

/-- The domain of the partial coordinate action need only contain a set of
shift generators. For a map defined on the larger submodule, the extension
problem then splits into a coordinate test and a shift extension problem. -/
theorem existsUnique_semiconj_lift_iff_of_iSup_zpow_smul_eq_top
    {U D : Submodule R M} (hD : D ≤ U) (hX : D.map p.X.val ≤ U)
    (ht : ⨆ j : ℤ, p.F ^ j • D = ⊤) (f : U →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧
      ∀ z, Function.Semiconj g (p.lift z) (r.lift z)) ↔
      (∀ x y : U, p.X • x.val = y.val → f y = r.X • f x) ∧
        ∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ Function.Semiconj g p.F.val r.F.val := by
  have heq : (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧
        ∀ z, Function.Semiconj g (p.lift z) (r.lift z)) ↔
      (∃! g : M →ₗ[R] N, ((∀ x : U, g x.val = f x) ∧ Function.Semiconj g p.F.val r.F.val) ∧
        ∀ z, Function.Semiconj g (p.lift z) (r.lift z)) :=
    existsUnique_congr fun g ↦
      ⟨fun ⟨hg, h⟩ ↦ ⟨⟨hg, ((p.semiconj_lift_iff r g).mp h).2⟩, h⟩, fun ⟨⟨hg, _⟩, h⟩ ↦ ⟨hg, h⟩⟩
  rw [heq, QPainleve.existsUnique_and_iff
    (A := ∀ x y : U, p.X • x.val = y.val → f y = r.X • f x), and_comm]
  rintro g ⟨hg, hf⟩
  rw [p.semiconj_lift_iff_of_iSup_zpow_smul_eq_top r ht g hf]
  refine ⟨fun h x y e ↦ ?_, fun h x hx ↦ ?_⟩
  · have hX' := ((p.semiconj_lift_iff r g).mp
      ((p.semiconj_lift_iff_of_iSup_zpow_smul_eq_top r ht g hf).mpr h)).1
    rw [← hg, ← hg, ← e, hX']
  · have e := h ⟨x, hD hx⟩ ⟨_, Submodule.map_le_iff_le_comap.mp hX hx⟩ rfl
    rwa [← hg, ← hg] at e

/-- The equalizers testing the two operators cut out the full space of intertwiners. -/
def intertwiners : Submodule R (M →ₗ[R] N) :=
  (LinearMap.lcomp R N p.F.val).eqLocus (LinearMap.compRight R r.F.val) ⊓
    (LinearMap.lcomp R N p.X.val).eqLocus (LinearMap.compRight R r.X.val)

theorem intertwiners_def :
    p.intertwiners r =
      (LinearMap.lcomp R N p.F.val).eqLocus (LinearMap.compRight R r.F.val) ⊓
        (LinearMap.lcomp R N p.X.val).eqLocus (LinearMap.compRight R r.X.val) := (rfl)

theorem mem_intertwiners_iff (f : M →ₗ[R] N) :
    f ∈ p.intertwiners r ↔
      Function.Semiconj f p.F.val r.F.val ∧ Function.Semiconj f p.X.val r.X.val := by
  simp only [intertwiners_def, Submodule.mem_inf, LinearMap.mem_eqLocus, LinearMap.ext_iff]
  rfl

theorem mem_intertwiners_iff_semiconj_lift (f : M →ₗ[R] N) :
    f ∈ p.intertwiners r ↔ ∀ z, Function.Semiconj f (p.lift z) (r.lift z) := by
  rw [mem_intertwiners_iff, semiconj_lift_iff, and_comm]
  rfl

open LinearMap.GeneralLinearGroup

variable {p r} {f : M →ₗ[R] N}

/-- Every ordered monomial and its integer powers preserve the expansion
image, including in the inverse-coordinate chart. -/
theorem ordered_zpow_smul_range (hf : f ∈ p.intertwiners r) (i j k : ℤ) :
    (toLinearEquiv r.X ^ i * toLinearEquiv r.F ^ j) ^ k • f.range = f.range := by
  obtain ⟨hF, hX⟩ := (p.mem_intertwiners_iff r f).mp hf
  exact (MulAction.stabilizer (N ≃ₗ[R] N) f.range).zpow_mem
    (MulAction.ordered_zpow_smul_eq_self
      ((toLinearEquiv p.X).map_range_of_intertwine (toLinearEquiv r.X) f f hX)
      ((toLinearEquiv p.F).map_range_of_intertwine (toLinearEquiv r.F) f f hF) i j) k

end QPainleve.IntegralTorus.Operators
