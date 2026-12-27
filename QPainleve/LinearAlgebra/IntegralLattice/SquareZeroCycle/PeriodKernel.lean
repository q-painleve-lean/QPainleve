/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Rank
public import Mathlib.GroupTheory.OrderOfElement

/-! # The short vectors in the kernel of a boundary period -/

public section

open Submodule Multiplicative

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}

/-- In positive index one, the orthogonal complement of a primitive isotropic
vector has strictly negative square away from its integral multiples. -/
theorem integralForm_self_neg_of_notMem_span [L.IsNondegenerate] (hsig : L.sigPos = 1)
    {δ x : L} (hp : IsPrimitive δ) (h0 : L.integralForm δ δ = 0)
    (hx : L.integralForm δ x = 0) (hn : x ∉ ℤ ∙ δ) : L.integralForm x x < 0 := by
  let y : L.integralForm.orthogonal (ℤ ∙ δ) :=
    ⟨x, LinearMap.BilinForm.mem_orthogonal_span_singleton_iff.mpr hx⟩
  have hy := (L.isotropicQuotientMap_eq_zero_iff hp y).not.mpr hn
  have hd := L.isNegDef_isotropicQuotient_of_sigPos_eq_one hsig hp.ne_zero h0
  have h := (L.isotropicQuotient δ).isNegDef_iff.mp hd _
    (Submodule.coe_eq_zero.not.mpr hy)
  have he : (L.isotropicQuotient δ).integralForm (L.isotropicQuotientMap δ y)
      (L.isotropicQuotientMap δ y) = L.integralForm x x :=
    L.integralForm_restrictRadicalQuotientMap _ y y
  rw [← (L.isotropicQuotient δ).integralForm_cast, he] at h
  exact_mod_cast h

namespace SquareZeroCycle

variable {n : ℕ} [NeZero n] (C : SquareZeroCycle L n) {G : Type*} [Group G]
  (χ : Multiplicative C.cycleOrthogonal →* G)

local notation "δ" => (Subtype.mk C.nullClass C.nullClass_mem_cycleOrthogonal : C.cycleOrthogonal)
local notation "q" => χ (ofAdd δ)

/-- Infinite order of the boundary period already forces strict negativity
on nonzero classes of trivial period. -/
theorem integralForm_self_neg_of_period_eq_one [L.IsNondegenerate] (hsig : L.sigPos = 1)
    (hq : orderOf q = 0) {x : C.cycleOrthogonal} (hx : x ≠ 0) (hχ : χ (ofAdd x) = 1) :
    L.integralForm x x < 0 := by
  apply integralForm_self_neg_of_notMem_span hsig C.isPrimitive_nullClass
    C.integralForm_nullClass_self
  · rw [L.isSymm_integralForm.eq]
    exact (C.mem_nullOrthogonal_iff _).mp (C.cycleOrthogonal_le_nullOrthogonal x.property)
  intro h
  obtain ⟨m, hm⟩ := mem_span_singleton.mp h
  have he : m • δ = x := Subtype.ext hm
  rw [← he, ofAdd_zsmul, map_zpow, ← orderOf_dvd_iff_zpow_eq_one, hq,
    Nat.cast_zero, zero_dvd_iff] at hχ
  exact hx (he.symm.trans (by rw [hχ, zero_smul]))

/-- Shifting an orthogonal class by the null class preserves its square.
This statement also applies to a singular ambient lattice. -/
theorem integralForm_sub_zsmul_nullClass_self (x : C.cycleOrthogonal) (m : ℤ) :
    L.integralForm (x.val - m • C.nullClass) (x.val - m • C.nullClass) =
      L.integralForm x x := by
  have hx := (C.mem_nullOrthogonal_iff _).mp (C.cycleOrthogonal_le_nullOrthogonal x.property)
  simp [map_sub, map_smul, hx, (L.isSymm_integralForm.eq C.nullClass x).trans hx,
    C.integralForm_nullClass_self]

/-- Root avoidance modulo the boundary period is exactly root avoidance
in the kernel. Translation by a multiple of the null class removes any
prescribed power of the period. -/
theorem root_period_avoidance_iff :
    (∀ x : C.cycleOrthogonal, L.integralForm x x = -2 → ∀ m : ℤ, χ (ofAdd x) ≠ q ^ m) ↔
      ∀ x : C.cycleOrthogonal, L.integralForm x x = -2 → χ (ofAdd x) ≠ 1 := by
  constructor
  · intro h x hx
    simpa using h x hx 0
  intro h x hx m he
  apply h (x - m • δ) ((C.integralForm_sub_zsmul_nullClass_self x m).trans hx)
  rw [ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, he, div_self']

/-- Period condition (G) is equivalent to a gap in the kernel. Only the
class being tested needs even square. For a curve off the boundary the
adjunction bound and parity therefore force a trivial-period class to vanish. -/
theorem period_avoidance_iff_kernel_bound [L.IsNondegenerate] (hsig : L.sigPos = 1) :
    (orderOf q = 0 ∧
      ∀ x : C.cycleOrthogonal, L.integralForm x x = -2 → ∀ m : ℤ, χ (ofAdd x) ≠ q ^ m) ↔
      ∀ x : C.cycleOrthogonal, x ≠ 0 → χ (ofAdd x) = 1 →
        Even (L.integralForm x x) → L.integralForm x x ≤ -4 := by
  rw [C.root_period_avoidance_iff]
  constructor
  · rintro ⟨hq, hr⟩ x hx he ⟨a, ha⟩
    have := C.integralForm_self_neg_of_period_eq_one χ hsig hq hx he
    have hne : L.integralForm x x ≠ -2 := fun h ↦ hr x h he
    omega
  intro h
  constructor
  · rw [orderOf_eq_zero_iff']
    intro m hm he
    have hne : (m : ℤ) • δ ≠ 0 := by
      have hd : δ ≠ 0 := fun h ↦ C.nullClass_ne_zero (congrArg Subtype.val h)
      exact smul_ne_zero (by omega) hd
    have hz : L.integralForm ((m : ℤ) • C.nullClass) ((m : ℤ) • C.nullClass) = 0 := by
      simp [C.integralForm_nullClass_self]
    have hb := h _ hne (by rw [ofAdd_zsmul, map_zpow, zpow_natCast, he]) (by
      change Even (L.integralForm ((m : ℤ) • C.nullClass) ((m : ℤ) • C.nullClass))
      rw [hz]; exact Even.zero)
    change L.integralForm ((m : ℤ) • C.nullClass) ((m : ℤ) • C.nullClass) ≤ -4 at hb
    omega
  · intro x hx he
    have hne : x ≠ 0 := by
      rintro rfl
      simp at hx
    have := h x hne he ⟨-1, by omega⟩
    omega

end SquareZeroCycle

end TauCeti.IntegralLattice
