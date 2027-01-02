/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
import TauCeti.LinearAlgebra.Submodule.EqOn
import TauCeti.Algebra.Group.Action.Pow

/-! # Extending partial intertwiners from a generating submodule -/

public section

open scoped Pointwise
open Module Submodule Function

namespace QPainleve.IntegralTorus.Operators

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {q : Rˣ}
    (p : Operators q (End R M)) (r : Operators q (End R N))

/-- The domain of the partial coordinate action need only contain a set of
shift generators. For a map defined on the larger submodule, the extension
problem then splits into a coordinate test and a shift extension problem. -/
theorem existsUnique_semiconj_lift_iff_of_iSup_zpow_smul_eq_top
    {U D : Submodule R M} (hD : D ≤ U) (hX : D.map p.X.val ≤ U)
    (ht : ⨆ j : ℤ, p.F ^ j • D = ⊤) (f : U →ₗ[R] N) :
    (∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ ∀ z, Semiconj g (p.lift z) (r.lift z)) ↔
      (∀ x y : U, p.X • x.val = y.val → f y = r.X • f x) ∧
        ∃! g : M →ₗ[R] N, (∀ x : U, g x.val = f x) ∧ Semiconj g p.F.val r.F.val := by
  constructor
  · rintro ⟨g, ⟨hg, h⟩, -⟩
    obtain ⟨hx, hf⟩ := (p.semiconj_lift_iff r g).mp h
    refine ⟨fun x y e ↦ ?_, g, ⟨hg, hf⟩, ?_⟩
    · rw [← hg, ← hg, ← e, hx]
    · rintro u ⟨hu, hf'⟩
      apply Submodule.hom_ext_of_iSup_eq_top ht
      rintro j _ ⟨x, h, rfl⟩
      have he : u x = g x := (hu ⟨x, hD h⟩).trans (hg ⟨x, hD h⟩).symm
      change u (p.F ^ j • x) = g (p.F ^ j • x)
      rw [TauCeti.apply_zpow_smul (a := p.F) (b := r.F) (f := u) hf',
        TauCeti.apply_zpow_smul (a := p.F) (b := r.F) (f := g) hf, he]
  rintro ⟨hx, g, ⟨hg, h⟩, hu⟩
  refine ⟨g, ⟨hg, (p.semiconj_lift_iff_of_iSup_zpow_smul_eq_top r ht g h).mpr ?_⟩, ?_⟩
  · intro x h
    have e := hx ⟨x, hD h⟩ ⟨_, map_le_iff_le_comap.mp hX h⟩ rfl
    rw [← hg, ← hg] at e
    exact e
  · rintro u ⟨h₀, h⟩
    exact hu u ⟨h₀, ((p.semiconj_lift_iff r u).mp h).2⟩

end QPainleve.IntegralTorus.Operators
