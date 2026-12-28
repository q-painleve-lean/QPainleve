/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.Roots
public import QPainleve.Geometry.Toric.CharacterTorus.Period.Map
public import QPainleve.Geometry.Toric.CharacterTorus.Period.Localization
import QPainleve.Algebra.Ring.Units

/-!
# The exclusions needed for labelled orbits on one ray

The differences of labels on repeated rays form a subset of the roots.
Excluding precisely these periods separates all sites on each ray. This
criterion is stated over a ring, so it remains valid after base change.
-/

public noncomputable section

open TauCeti SplitTorus Multiplicative QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

variable {N I : Type*} [AddCommGroup N] [Fintype I] (v : I → N)

local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ v)

section Separation

variable {R : Type*} [Ring R] (t : I → Rˣ) (q : Rˣ)

/-- The translates of centers on the same ray are pairwise disjoint, including
the translates of a single center by different powers. -/
def SameRaySeparated : Prop :=
  ∀ i j, v i = v j → ∀ m n : ℤ, (i, m) ≠ (j, n) →
    IsUnit ((↑(t i * q ^ m) : R) - ↑(t j * q ^ n))

omit [AddCommGroup N] [Fintype I] in
/-- The unit test for separation of integral translates on each ray. -/
theorem sameRaySeparated_iff :
    SameRaySeparated v t q ↔
      ∀ i j, v i = v j → ∀ m n : ℤ, (i, m) ≠ (j, n) →
        IsUnit ((↑(t i * q ^ m) : R) - ↑(t j * q ^ n)) := Iff.rfl

omit [AddCommGroup N] [Fintype I] in
/-- Separation persists under a homomorphism of base rings. -/
theorem SameRaySeparated.map {v : I → N} {t : I → Rˣ} {q : Rˣ} (hs : SameRaySeparated v t q)
    {S : Type*} [Ring S] (f : R →+* S) :
    SameRaySeparated v (fun i ↦ Units.map f.toMonoidHom (t i)) (Units.map f.toMonoidHom q) := by
  intro i j hv m n hne
  have h := (hs i j hv m n hne).map f
  rw [map_sub] at h
  rw [← map_zpow, ← map_zpow, ← map_mul, ← map_mul]
  exact h

end Separation

variable {R : Type*} [CommRing R] (t : I → Rˣ) (q : Rˣ)

variable (d : (Fintype.linearCombination ℤ v).ker)
local notation "z" => (SplitTorus.periodMap v t (ofAdd d))

omit [Fintype I] [AddCommGroup N] in
/-- Unit differences of all translated ratios suffice for same-ray separation. -/
theorem sameRaySeparated_of_isUnit_div
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hr : ∀ i j, i ≠ j → v i = v j → ∀ n : ℤ,
      IsUnit (((t j / t i : Rˣ) : R) - ↑(q ^ n : Rˣ))) :
    SameRaySeparated v t q := by
  intro i j hv m n hne
  let ξ := fun a : {j // v j = v i} ↦ t a.val
  have hξ (a b : {j // v j = v i}) (hab : a ≠ b) (l : ℤ) :
      IsUnit ((ξ a : R) - ↑(q ^ l * ξ b)) := by
    have hu := Units.isUnit_mul_zpow_sub_mul_zpow (m := 0) (n := l) (x := ξ a) (y := ξ b)
      (q := q) (by
        rw [sub_zero]
        exact hr b a (fun h ↦ hab (Subtype.ext h.symm)) (b.property.trans a.property.symm) l)
    rwa [zpow_zero, mul_one, mul_comm (ξ b)] at hu
  rw [mul_comm (t i), mul_comm (t j)]
  apply Units.isUnit_sub_translate hq hξ
    (i := ⟨i, rfl⟩) (j := ⟨j, hv.symm⟩) (m := m) (n := n)
  exact fun e ↦ hne (congrArg (fun pair ↦ (pair.1.val, pair.2)) e)

/-- Excluding label differences suffices to separate every pair of sites. -/
theorem sameRaySeparated_of_admissible
    (h : Admissible d (sameRayRoots v) (SplitTorus.periodMap v t)) :
    SameRaySeparated v t z := by
  classical
  rw [admissible_iff_isUnit_sub] at h
  obtain ⟨hq, hr⟩ := h
  refine sameRaySeparated_of_isUnit_div v t z hq fun i j hij hv n ↦ ?_
  have hk : Pi.single i (1 : ℤ) - Pi.single j 1 ∈ K := by
    simp [LinearMap.mem_ker, hv]
  rw [← periodMap_sub_single v t (i := i) (j := j) hk]
  apply hr
  exact (mem_sameRayRoots_iff v _).mpr ⟨i, j, hij, hv, rfl⟩

omit [AddCommGroup N] [Fintype I] in
/-- Normalize the first translated site to recover the ratio test. -/
theorem SameRaySeparated.isUnit_div_sub_zpow {v : I → N} {t : I → Rˣ} {q : Rˣ}
    (hs : SameRaySeparated v t q) {i j : I}
    (hv : v i = v j) {n : ℤ} (hne : i ≠ j ∨ n ≠ 0) :
    IsUnit (((t j / t i : Rˣ) : R) - ↑(q ^ n : Rˣ)) := by
  have he := (hs j i hv.symm 0 n (by
    rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp at hne)).mul ((t i)⁻¹).isUnit
  rw [zpow_zero, mul_one, sub_mul, ← Units.val_mul, ← Units.val_mul,
    mul_comm (t i), mul_assoc, mul_inv_cancel, mul_one, ← div_eq_mul_inv] at he
  exact he

/-- With the normal-period condition in force, same-ray exclusions are
equivalent to separation, even for an empty family. -/
theorem admissible_sameRayRoots_iff_of_empty
    (hq : Admissible d ∅ (SplitTorus.periodMap v t)) :
    Admissible d (sameRayRoots v) (SplitTorus.periodMap v t) ↔ SameRaySeparated v t z := by
  classical
  refine ⟨sameRaySeparated_of_admissible v t d, fun h ↦ ?_⟩
  rw [admissible_iff_isUnit_sub]
  refine ⟨admissible_empty_iff.mp hq, ?_⟩
  intro x hx n
  obtain ⟨i, j, hij, hv, he⟩ := (mem_sameRayRoots_iff v x).mp hx
  have hk : Pi.single i (1 : ℤ) - Pi.single j 1 ∈ K := he ▸ x.property
  rw [show x = ⟨_, hk⟩ from Subtype.ext he, periodMap_sub_single v t hk]
  exact h.isUnit_div_sub_zpow hv (Or.inl hij)

/-- On a nonempty family the same-ray test detects all required exclusions,
including the positive multiples of the null class. -/
theorem admissible_sameRayRoots_iff [Nonempty I] :
    Admissible d (sameRayRoots v) (SplitTorus.periodMap v t) ↔ SameRaySeparated v t z := by
  refine ⟨sameRaySeparated_of_admissible v t d, fun h ↦ ?_⟩
  refine (admissible_sameRayRoots_iff_of_empty v t d ?_).mpr h
  rw [admissible_empty_iff]
  intro n hn
  obtain ⟨i⟩ := ‹Nonempty I›
  have H := h.isUnit_div_sub_zpow (i := i) (j := i) rfl (n := (n : ℤ))
    (Or.inr (by omega))
  simpa only [div_self', Units.val_one, zpow_natCast, Units.val_pow_eq_pow_val, neg_sub]
    using H.neg

end QPainleve.Toric
