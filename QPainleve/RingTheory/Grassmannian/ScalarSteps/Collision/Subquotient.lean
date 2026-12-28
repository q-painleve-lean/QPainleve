/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Scalar
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Collision.Exact
import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-! # The obstruction on two consecutive factors with equal scalar -/

public section

open Module Module.Grassmannian Function
open scoped Module.Grassmannian

namespace Submodule.Subquotient

section Shift

variable {R M S : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Semiring S] [SMul S R] [Module S M] [IsScalarTower S R M] [SMulCommClass R S M]
    {U L V : Submodule R M} (hl : L ≤ V) (hu : U ≤ L)

local notation "j" => Subquotient.map (p := L) (q := U) (p' := V) (q' := U)
  LinearMap.id hl le_rfl
local notation "π" => Subquotient.map (p := V) (q := U) (p' := V) (q' := L)
  LinearMap.id le_rfl hu

variable {T : End R M} {a : S} (hv : V ≤ V.comap T) (hb : U ≤ U.comap T)
    (ht : V ≤ L.comap (T - a • 1)) (hs : L ≤ U.comap (T - a • 1))

/-- At a double scalar the shifted action factors through the natural
map between the two consecutive subquotients. -/
theorem map_sub_smul_eq_comp :
    Subquotient.map T hv hb - a • 1 = j ∘ₗ Subquotient.map (T - a • 1) ht hs ∘ₗ π := by
  rw [← map_sub_smul_one, ← Subquotient.map_comp, ← Subquotient.map_comp]
  rfl

end Shift

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {U L V : Submodule R M} (hl : L ≤ V) (hu : U ≤ L)

variable {T : End R M} {a : R} (hv : V ≤ V.comap T) (hb : U ≤ U.comap T)
    (ht : V ≤ L.comap (T - a • 1)) (hs : L ≤ U.comap (T - a • 1))

local notation "D" => Subquotient.map T hv hb
local notation "C" => Subquotient.map (T - a • 1) ht hs

variable {r s : ℕ} [Module.Finite R (V.Subquotient L)] [Projective R (V.Subquotient L)]
    [Module.Finite R (L.Subquotient U)] [Projective R (L.Subquotient U)]
    (hr : ∀ x, rankAtStalk (R := R) (L.Subquotient U) x = r)

include hl hu ht hs hr

/-- At a collision the map between the original successive factors
determines the exchange locus even over a nonreduced base. -/
theorem canExchange_iff_minorsIdeal (hs' : ∀ x, rankAtStalk (R := R) (V.Subquotient L) x = s) :
    CanExchange D a a r s ↔ (LinearMap.range C).minorsIdeal (min r s) = ⊤ := by
  obtain ⟨heq, hi, hp⟩ := shortExact_restrictScalars R hl hu
  exact heq.canExchange_iff_minorsIdeal hi hp
    (map_sub_smul_eq_comp hl hu hv hb ht hs) hs' hr

/-- In particular, two equally large adjacent factors with the same
scalar can cross precisely when the induced lowering map is an isomorphism. -/
theorem canExchange_iff_bijective (he : ∀ x, rankAtStalk (R := R) (V.Subquotient L) x = r) :
    CanExchange D a a r r ↔ Bijective C := by
  obtain ⟨heq, hi, hp⟩ := shortExact_restrictScalars R hl hu
  exact heq.canExchange_iff_bijective hi hp
    (map_sub_smul_eq_comp hl hu hv hb ht hs) he hr rfl

end Submodule.Subquotient
