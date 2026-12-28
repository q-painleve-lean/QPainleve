/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange
public import QPainleve.LinearAlgebra.Prod.BlockTriangular
import TauCeti.LinearAlgebra.Prod

/-! # Adjacent scalar factors in a splitting of the ambient module -/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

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

local notation "P₀" => ofSurjective (snd R V W) snd_surjective hw

/-- The original middle step is the first summand. -/
theorem HasScalarSteps.blockTriangular : (P₀).HasScalarSteps T a b := by
  rw [iff_apply, toSubmodule_ofSurjective]
  simp [Prod.ext_iff]

include hw in
/-- The row of the shifted matrix can be surjective even when the off-diagonal
block alone does not span the first factor. -/
theorem CanExchange.of_row (hs : Function.Surjective (((a - b) • LinearMap.id).coprod C)) (r : ℕ) :
    CanExchange T a b r s :=
  CanExchange.of_range_eq (P := P₀) (by
    rw [toSubmodule_ofSurjective, End.range_blockTriangular_sub_right_of_row a b C hs])

include hw in
/-- Surjectivity of the off-diagonal block suffices even at a collision. -/
theorem CanExchange.of_surjective (hc : Function.Surjective C) (r : ℕ) :
    CanExchange T a b r s := by
  apply CanExchange.of_row a b C hw
  rw [LinearMap.surjective_coprod_iff, LinearMap.range_eq_top.mpr hc, sup_top_eq]

end Grassmannian

end Module
