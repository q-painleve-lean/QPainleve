/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Equiv.Basic
import TauCeti.Algebra.Group.Action.Pow
import Mathlib.GroupTheory.GroupAction.FixedPoints

/-! # Changes of a translating automorphism on invariant submodules -/

public section

namespace Submodule

open scoped Pointwise

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- A unit rescaling and a power of a stabilizer preserve the image. -/
theorem smul_eq_of_twist {B U V : M ≃ₗ[R] M} {r : R} (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) {L : Submodule R M} (hL : B • L = L) :
    V • L = U • L := by
  have hk : B ^ k • L = L := MulAction.mem_fixedBy_zpow (g := B) (a := L) hL k
  conv_rhs => rw [← hk]
  change L.map V.toLinearMap = (L.map (B ^ k).toLinearMap).map U.toLinearMap
  rw [← map_comp, show V.toLinearMap = r • (U.toLinearMap ∘ₗ (B ^ k).toLinearMap)
    from LinearMap.ext hv, map_smul_of_isUnit _ _ hr]

/-- Suppose B and U commute up to a unit. If B maps a submodule onto
itself, replacing U by r U Bᵏ for any scalar unit r gives the same
translates of that submodule for all integer powers. -/
theorem zpow_smul_eq_of_twist {B U V : M ≃ₗ[R] M} {q r : R} (hq : IsUnit q)
    (h : ∀ x, B (U x) = q • U (B x)) (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) {P : Submodule R M} (hp : B • P = P) (l : ℤ) :
    V ^ l • P = U ^ l • P := by
  have hc (L : Submodule R M) : B • U • L = U • B • L := by
    change (L.map U.toLinearMap).map B.toLinearMap = (L.map B.toLinearMap).map U.toLinearMap
    rw [← map_comp, ← map_comp, show B.toLinearMap ∘ₗ U.toLinearMap =
      q • (U.toLinearMap ∘ₗ B.toLinearMap) from LinearMap.ext h, map_smul_of_isUnit _ _ hq]
  have hs (i : ℤ) : V • U ^ i • P = U ^ (i + 1) • P := by
    have hi : B • U ^ i • P = U ^ i • P := by
      rw [TauCeti.apply_zpow_smul (f := (B • ·)) hc, hp]
    rw [add_comm, zpow_add, zpow_one, mul_smul]
    exact smul_eq_of_twist hr hv hi
  simpa using TauCeti.zpow_smul_eq_add_zsmul (c := fun i : ℤ ↦ U ^ i • P) hs l 0

/-- An automorphism shifting a family by one translates it under all integer powers. -/
theorem map_zpow_eq_add {P : ℤ → Submodule R M} {U : M ≃ₗ[R] M}
    (hu : ∀ i, (P i).map U.toLinearMap = P (i + 1)) (l i : ℤ) :
    (P i).map (U ^ l).toLinearMap = P (l + i) := by
  change U ^ l • P i = _
  simpa only [smul_eq_mul, mul_one, add_comm i] using
    TauCeti.zpow_smul_eq_add_zsmul (g := U) (c := P) (t := 1) hu l i

/-- The modified automorphism has the same degree on every stage. -/
theorem map_zpow_eq_add_of_twist {B U V : M ≃ₗ[R] M} {P : ℤ → Submodule R M} {r : R}
    (hu : ∀ i, (P i).map U.toLinearMap = P (i + 1))
    (hb : ∀ i, (P i).map B.toLinearMap = P i) (hr : IsUnit r) {k : ℤ}
    (hv : ∀ x, V x = r • U ((B ^ k) x)) (l i : ℤ) :
    (P i).map (V ^ l).toLinearMap = P (l + i) := by
  apply map_zpow_eq_add (U := V) _ l i
  intro j
  exact (smul_eq_of_twist (B := B) (V := V) (U := U) (k := k) (L := P j) hr hv (hb j)).trans (hu j)

end Submodule
