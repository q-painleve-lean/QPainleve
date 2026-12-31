/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Rational
public import QPainleve.Algebra.QuantumTorus.Ray.Localized
import TauCeti.Order.GaloisConnection.Closeds

/-! # Rational spans along a degree-one ray -/

public noncomputable section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (L : Type*) [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {w : N} (hw : x w = 1)
    {σ : L →+* L} {G : W →ₛₗ[σ] W}
    (hg : Function.Semiconj f (a (of (ofAdd (o.intersectionForm w)))) G)

variable {L}

local notation "Stable" => {V : Submodule L W // V.comap G = V}

include hw hx hg in
private theorem invariant_comap (V : Stable) :
    ∀ l, ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈ (a l).invtSubmodule :=
  (forall_mem_invtSubmodule_comap_iff hw (r := (isUnit_T 1).unit) hx K[T;T⁻¹]⁰ f hg _).mpr
    V.property

/-- The invariant full preimage of a rational subspace. -/
def invariantComap (V : Stable) : InvariantSubmodule a :=
  InvariantSubmodule.comap f V.val (invariant_comap hx f hw hg V)

@[simp] theorem coe_invariantComap (V : Stable) :
    (invariantComap hx f hw hg V).val =
      ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K :=
  InvariantSubmodule.coe_comap f V.val (invariant_comap hx f hw hg V)

/-- Rationalization and full preimage form a Galois insertion. -/
def invariantSpanGI :
    GaloisInsertion (invariantSpan hx f hg) (invariantComap hx f hw hg) :=
  invariantSpanGIOfInvariantComap hx f hg (invariant_comap hx f hw hg)

@[simp] theorem invariantComap_invariantSpan (S : InvariantSubmodule a) :
    invariantComap hx f hw hg (invariantSpan hx f hg S) = invariantSaturation hx S := by
  apply Subtype.ext
  rw [coe_invariantComap, coe_invariantSpan]
  exact comap_span_image_eq_invariantSaturation hx f L S

@[simp] theorem invariantSpan_invariantComap (V : Stable) :
    invariantSpan hx f hg (invariantComap hx f hw hg V) = V :=
  (invariantSpanGI hx f hw hg).l_u_eq V

/-- Full preimage identifies rational subspaces stable in both directions
with saturated invariant coefficient submodules. -/
def invariantSaturatedOrderIso : Stable ≃o (invariantSaturation hx).Closeds :=
  (invariantSpanGI hx f hw hg).orderIsoCloseds _ fun S ↦
    (invariantComap_invariantSpan hx f hw hg S).symm

@[simp] theorem coe_invariantSaturatedOrderIso_apply (V : Stable) :
    (invariantSaturatedOrderIso hx f hw hg V).val = invariantComap hx f hw hg V := by
  rw [invariantSaturatedOrderIso, GaloisInsertion.coe_orderIsoCloseds_apply]

@[simp] theorem invariantSaturatedOrderIso_symm_apply (S : (invariantSaturation hx).Closeds) :
    (invariantSaturatedOrderIso hx f hw hg).symm S = invariantSpan hx f hg S.val := by
  rw [invariantSaturatedOrderIso, GaloisInsertion.orderIsoCloseds_symm_apply]

end QPainleve.IntegralTorus
