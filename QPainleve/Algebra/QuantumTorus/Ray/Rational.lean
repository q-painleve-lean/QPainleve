/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Saturation
public import QPainleve.Algebra.QuantumTorus.Ray.Localized
import QPainleve.Algebra.Module.LocalizedModule.Invariant
import TauCeti.LinearAlgebra.Span.Basic

/-! # Rational spans of invariant submodules -/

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

/-- Pulling a rational span back to the coefficient module gives
exactly its Laurent saturation. -/
theorem comap_span_image_eq_invariantSaturation (S : InvariantSubmodule a) :
    (((span L (f '' S.val)).restrictScalars K[T;T⁻¹]).comap f).restrictScalars K =
      (invariantSaturation hx S).val := by
  rw [coe_invariantSaturation, ← comap_localized' L _ f, localized'_eq_span, coe_invariantLaurent]

/-- Equality of rational spans is precisely equality of saturations,
independently of any action on the localization. -/
theorem span_image_eq_iff_invariantSaturation_eq (S U : InvariantSubmodule a) :
    span L (f '' S.val) = span L (f '' U.val) ↔
      invariantSaturation hx S = invariantSaturation hx U := by
  rw [← Subtype.val_inj, ← comap_span_image_eq_invariantSaturation hx f L,
    ← comap_span_image_eq_invariantSaturation hx f L,
    (restrictScalars_injective K K[T;T⁻¹] M).eq_iff,
    (localized'gi L K[T;T⁻¹]⁰ f).u_injective.eq_iff]

variable {L}

section

variable {m : Dual ℤ N} (he : Function.Semiconj f (a (of (ofAdd m))) G)

include hx he in
/-- The rational span of an invariant submodule is preserved and
reflected by the semilinear extension of any character. Neither injectivity of
the localization map nor bijectivity of the action is required. -/
theorem comap_span_image_eq_of_forall_mem_invtSubmodule {S : Submodule K M}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) :
    (span L (f '' S)).comap G = span L (f '' S) := by
  rw [comap_eq_iff_forall_mem_of_isLocalizedModule K[T;T⁻¹]⁰ he]
  intro z
  have hi := (forall_mem_invtSubmodule_iff_isRayEquivariant_const 0).mp
    (invariantSaturation hx ⟨S, hs⟩).property
  have h := hi.smul_mem_iff m 0 z
  rw [← comap_span_image_eq_invariantSaturation hx f L] at h
  exact h

/-- Rationalization of a torus-invariant submodule. -/
def invariantSpan (S : InvariantSubmodule a) : {V : Submodule L W // V.comap G = V} :=
  ⟨span L (f '' S.val), comap_span_image_eq_of_forall_mem_invtSubmodule hx f he S.property⟩

@[simp] theorem coe_invariantSpan (S : InvariantSubmodule a) :
    (invariantSpan hx f he S).val = span L (f '' S.val) := (rfl)

@[simp] theorem invariantSpan_invariantSaturation (S : InvariantSubmodule a) :
    invariantSpan hx f he (invariantSaturation hx S) = invariantSpan hx f he S := by
  rw [← Subtype.val_inj, coe_invariantSpan, coe_invariantSpan,
    span_image_eq_iff_invariantSaturation_eq hx f, ClosureOperator.idempotent]

end

local notation "Stable" => {V : Submodule L W // V.comap G = V}

/-- The invariant full preimage of a rational subspace. -/
def invariantPreimage (V : Stable) : InvariantSubmodule a :=
  ⟨((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K,
    (forall_mem_invtSubmodule_comap_iff hw (r := (isUnit_T 1).unit) hx K[T;T⁻¹]⁰ f hg _).mpr
      V.property⟩

@[simp] theorem coe_invariantPreimage (V : Stable) :
    (invariantPreimage hx f hw hg V).val =
      ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K := (rfl)

/-- Rationalization and full preimage form a Galois insertion. -/
def invariantSpanGI :
    GaloisInsertion (invariantSpan hx f hg) (invariantPreimage hx f hw hg) := by
  apply GaloisConnection.toGaloisInsertion
  · intro S V
    exact span_image_le_iff
  · intro V
    exact (isGreatest_comap_with_span_image_eq hw (r := (isUnit_T 1).unit) hx
      K[T;T⁻¹]⁰ f hg V.property).1.2.ge

@[simp] theorem invariantPreimage_invariantSpan (S : InvariantSubmodule a) :
    invariantPreimage hx f hw hg (invariantSpan hx f hg S) = invariantSaturation hx S :=
  Subtype.ext (comap_span_image_eq_invariantSaturation hx f L S)

@[simp] theorem invariantSpan_invariantPreimage (V : Stable) :
    invariantSpan hx f hg (invariantPreimage hx f hw hg V) = V :=
  (invariantSpanGI hx f hw hg).l_u_eq V

/-- Full preimage identifies rational subspaces stable in both directions
with saturated invariant coefficient submodules. -/
def invariantSaturatedOrderIso : Stable ≃o (invariantSaturation hx).Closeds :=
  (invariantSpanGI hx f hw hg).orderIsoCloseds _ fun S ↦
    (invariantPreimage_invariantSpan hx f hw hg S).symm

@[simp] theorem coe_invariantSaturatedOrderIso_apply (V : Stable) :
    (invariantSaturatedOrderIso hx f hw hg V).val = invariantPreimage hx f hw hg V := by
  rw [invariantSaturatedOrderIso, GaloisInsertion.coe_orderIsoCloseds_apply]

@[simp] theorem invariantSaturatedOrderIso_symm_apply (S : (invariantSaturation hx).Closeds) :
    (invariantSaturatedOrderIso hx f hw hg).symm S = invariantSpan hx f hg S.val := by
  rw [invariantSaturatedOrderIso, GaloisInsertion.orderIsoCloseds_symm_apply]

end QPainleve.IntegralTorus
