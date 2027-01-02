/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Group.Action.Pow
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-! # Equivariant transport of ordered powers -/

public section

section

variable {R S M N : Type*} [Monoid R] [Monoid S]
    [MulAction S M] [MulAction R N] [MulAction S N] [SMulCommClass S R N]
    {z : S} {c : R} {f : M → N} (h : ∀ x, f (z • x) = c • z • f x)

include h in
/-- Commuting actions propagate a scalar rescaling through every natural power. -/
theorem Function.map_pow_smul_of_rescale (n : ℕ) (x : M) :
    f (z ^ n • x) = c ^ n • z ^ n • f x := by
  have hs : Function.Semiconj f (z • ·) ((c • ·) ∘ (z • ·)) := h
  have hc : Function.Commute (fun x : N ↦ c • x) (z • ·) := fun x ↦
    (smul_comm z c x).symm
  simpa only [hc.comp_iterate, smul_iterate, Function.comp_apply] using hs.iterate_right n x

end

namespace MulAction

variable {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    {f : X → Y} {z F : G} {z' F' : H}

/-- Intertwining both generators intertwines every ordered monomial. -/
theorem apply_ordered_smul (hz : ∀ x, f (z • x) = z' • f x)
    (hf : ∀ x, f (F • x) = F' • f x) (i j : ℤ) (x : X) :
    f ((z ^ i * F ^ j) • x) = (z' ^ i * F' ^ j) • f x := by
  rw [mul_smul, TauCeti.apply_zpow_smul hz, TauCeti.apply_zpow_smul hf, mul_smul]

/-- A common fixed point is fixed by every ordered product of integral powers. -/
theorem ordered_zpow_smul_eq_self {x : X} (hz : z • x = x) (hF : F • x = x) (i j : ℤ) :
    (z ^ i * F ^ j) • x = x := by
  let S := stabilizer G x
  exact S.mul_mem (S.zpow_mem hz i) (S.zpow_mem hF j)

end MulAction

open scoped Pointwise

/-- An equivariant surjection onto its image makes that image stable under
all integral powers of the acting element. -/
theorem MulAction.zpow_smul_range {G M W : Type*} [Group G] [MulAction G M]
    {g : G} {f : W → M} {e : W → W} (he : Function.Surjective e)
    (hf : ∀ w, f (e w) = g • f w) (i : ℤ) :
    g ^ i • Set.range f = Set.range f := by
  have h : g ∈ MulAction.stabilizer _ (Set.range f) := by
    rw [MulAction.mem_stabilizer_iff, ← Set.range_smul, ← funext hf]
    exact he.range_comp f
  exact (MulAction.stabilizer _ (Set.range f)).zpow_mem h i
