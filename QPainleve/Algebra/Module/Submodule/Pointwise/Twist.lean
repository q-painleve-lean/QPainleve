/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-! # Changes of a translating automorphism on invariant submodules -/

public section

namespace Submodule

open scoped Pointwise

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If `F` intertwines `X` with a scalar multiple of itself, the inverse
translate of an `X`-invariant submodule is invariant even for a nonunit scalar. -/
theorem le_comap_of_map_eq_of_twist {P Q : Submodule R M} {F : M ≃ₗ[R] M}
    (hf : P.map F.toLinearMap = Q) {X : Module.End R M} (hQ : Q ≤ Q.comap X)
    {q : R} (rel : ∀ x, F (X x) = q • X (F x)) : P ≤ P.comap X := by
  intro x hx
  have he : Q.comap F.toLinearMap = P := by
    rw [← hf, comap_map_eq_of_injective F.injective]
  change X x ∈ P
  rw [← he, mem_comap, LinearEquiv.coe_toLinearMap, rel]
  exact Q.smul_mem q (hQ (map_le_iff_le_comap.mp hf.le hx))

/-- A unit rescaling and a power of a stabilizer preserve the image. -/
theorem smul_eq_of_twist {B U V : M ≃ₗ[R] M} {r : R} (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) {L : Submodule R M} (hL : B • L = L) :
    V • L = U • L := by
  have hk : B ^ k • L = L := MulAction.mem_fixedBy_zpow (g := B) (a := L) hL k
  conv_rhs => rw [← hk]
  change L.map V.toLinearMap = (L.map (B ^ k).toLinearMap).map U.toLinearMap
  rw [← map_comp]
  exact map_eq_of_apply_eq_smul L hr hv

/-- Suppose B and U commute up to a unit. If B maps a submodule onto
itself, replacing U by r U Bᵏ for any scalar unit r gives the same
translates of that submodule for all integer powers. -/
theorem zpow_smul_eq_of_twist {B U V : M ≃ₗ[R] M} {q r : R} (hq : IsUnit q)
    (h : ∀ x, B (U x) = q • U (B x)) (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) {P : Submodule R M} (hp : B • P = P) (l : ℤ) :
    V ^ l • P = U ^ l • P := by
  have hc (L : Submodule R M) : B • U • L = U • B • L := by
    change (L.map U.toLinearMap).map B.toLinearMap = (L.map B.toLinearMap).map U.toLinearMap
    rw [← map_comp, ← map_comp]
    exact map_eq_of_apply_eq_smul L hq h
  have hs (i : ℤ) : V • U ^ i • P = U ^ (i + 1) • P := by
    have hi : B • U ^ i • P = U ^ i • P := by
      rw [TauCeti.apply_zpow_smul (f := (B • ·)) hc, hp]
    rw [add_comm, zpow_add, zpow_one, mul_smul]
    exact smul_eq_of_twist hr hv hi
  simpa using TauCeti.zpow_smul_eq_add_zsmul (c := fun i : ℤ ↦ U ^ i • P) hs l 0

/-- The modified automorphism has the same degree on every stage. -/
theorem map_zpow_eq_add_of_twist {B U V : M ≃ₗ[R] M} {P : ℤ → Submodule R M} {r : R}
    (hu : ∀ i, (P i).map U.toLinearMap = P (i + 1))
    (hb : ∀ i, (P i).map B.toLinearMap = P i) (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) (l i : ℤ) :
    (P i).map (V ^ l).toLinearMap = P (l + i) := by
  change V ^ l • P i = _
  suffices hs : ∀ j, V • P j = P (j + 1) by
    simpa only [smul_eq_mul, mul_one, add_comm i] using
      TauCeti.zpow_smul_eq_add_zsmul (g := V) (c := P) (t := 1) hs l i
  intro j
  exact (smul_eq_of_twist (B := B) (V := V) (U := U) (k := k) (L := P j) hr hv (hb j)).trans (hu j)

end Submodule
