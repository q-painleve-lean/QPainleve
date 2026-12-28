/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange
public import TauCeti.LinearAlgebra.Prod.Shear

/-! # Adjacent scalar factors in a splitting of the ambient module -/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

namespace End

/-- The lower bound for the exchanged step is the column (C,b−a). -/
theorem range_blockTriangular_sub_left :
    range (T - a • 1) = range (C.prod ((b - a) • LinearMap.id)) := by
  have he : T - a • 1 = C.prod ((b - a) • LinearMap.id) ∘ₗ snd R V W := by
    ext x <;> simp [sub_smul]
  rw [he, range_comp, Submodule.range_snd, Submodule.map_top]

/-- The upper bound for the exchanged step is the kernel of (a−b,C). -/
theorem ker_blockTriangular_sub_right :
    ker (T - b • 1) = ker (((a - b) • LinearMap.id).coprod C) := by
  ext x
  simp [Prod.ext_iff, sub_smul, sub_add_eq_add_sub]

theorem range_blockTriangular_sub_right (hc : Function.Surjective C) :
    range (T - b • 1) = ker (snd R V W) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    simp
  · rintro ⟨x, y⟩ hy
    change y = 0 at hy
    obtain ⟨w, hw⟩ := hc x
    exact ⟨(0, w), by simp [hy, hw]⟩

end End

namespace Grassmannian

variable {r s : ℕ}

/-- The two incidence equations in a block chart, valid on the wall as well. -/
theorem HasScalarSteps.iff_blockTriangular {Q : G(r, V × W; R)} :
    Q.HasScalarSteps T b a ↔
      (∀ w, (C w, (b - a) • w) ∈ Q.toSubmodule) ∧
        ∀ x ∈ Q.toSubmodule, C x.2 = (b - a) • x.1 := by
  rw [iff_range_ker, End.range_blockTriangular_sub_left, End.ker_blockTriangular_sub_right,
    range_le_iff_comap, eq_top_iff]
  simp [le_iff_mem_imp_mem, sub_smul, sub_add_eq_add_sub, eq_sub_iff_add_eq, sub_eq_zero,
    add_comm]

variable [Module.Finite R W] [Module.Projective R W] (hw : ∀ p, rankAtStalk (R := R) W p = s)

local notation "P" => ofSurjective (snd R V W) snd_surjective hw

/-- The original middle step is the first summand. -/
theorem HasScalarSteps.blockTriangular : (P).HasScalarSteps T a b := by
  rw [iff_apply, toSubmodule_ofSurjective]
  simp [Prod.ext_iff]

include hw in
/-- Surjectivity of the off-diagonal block gives the kernel formula on
the exchange locus, without dividing by the eigenvalue difference. -/
theorem CanExchange.of_surjective (hc : Function.Surjective C) (r : ℕ) :
    CanExchange T a b r s :=
  CanExchange.iff_isUnit_or_range.mpr (Or.inr (Or.inl ⟨P, by
    rw [toSubmodule_ofSurjective, End.range_blockTriangular_sub_right a b C hc]⟩))

end Grassmannian

end Module
