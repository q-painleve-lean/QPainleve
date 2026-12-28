/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Block
import Mathlib.RingTheory.Finiteness.Prod

/-! # Exchange on the locus of a split injective column -/

public section

open LinearMap
open scoped Module.Grassmannian

namespace Module

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (a b : R) (C : W →ₗ[R] V)

local notation "T" => End.blockTriangular (a • (1 : End R V)) (b • (1 : End R W)) C

namespace Grassmannian

variable {r s : ℕ} [Module.Finite R V] [Module.Projective R V]
    [Module.Finite R W] [Module.Projective R W] (hv : ∀ p, rankAtStalk (R := R) V p = r)
    (hw : ∀ p, rankAtStalk (R := R) W p = s)

include hv hw in
/-- If the column (C,b−a) is split injective, its image is the exchanged step. -/
theorem CanExchange.of_column {g : V × W →ₗ[R] W}
    (hg : Function.LeftInverse g (C.prod ((b - a) • LinearMap.id))) :
    CanExchange T a b r s := by
  have hd (p : PrimeSpectrum R) : rankAtStalk (R := R) (V × W) p = s + r := by
    rw [rankAtStalk_prod, Pi.add_apply, hv, hw, add_comm]
  apply CanExchange.iff_isUnit_or_range.mpr
  refine Or.inr (Or.inr ⟨ofLeftInverse hd hw _ g hg, ?_⟩)
  rw [End.range_blockTriangular_sub_left, toSubmodule_ofLeftInverse]

include hv hw in
/-- A left inverse of C works even on the eigenvalue collision locus. -/
theorem CanExchange.of_leftInverse {g : V →ₗ[R] W} (hg : Function.LeftInverse g C) :
    CanExchange T a b r s :=
  CanExchange.of_column a b C hv hw (g := g ∘ₗ fst R V W) hg

end Grassmannian

end Module
