/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Laurent
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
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

section

variable {R L W : Type*} [Semiring R] [Semiring L] [SMul K R] [SMul R L]
    [Module R M] [IsScalarTower K R M] [AddCommMonoid W] [Module R W] [Module L W]
    [IsScalarTower R L W] (f : M →ₗ[R] W) (V : Submodule L W)
    (hD : ∀ l, ((V.restrictScalars R).comap f).restrictScalars K ∈ (a l).invtSubmodule)

/-- Bundle a full preimage given its invariance under the torus. -/
def InvariantSubmodule.comap : InvariantSubmodule a :=
  ⟨((V.restrictScalars R).comap f).restrictScalars K, hD⟩

@[simp] theorem InvariantSubmodule.coe_comap :
    (InvariantSubmodule.comap f V hD).val =
      ((V.restrictScalars R).comap f).restrictScalars K := (rfl)

end

variable {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    (L : Type*) [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {σ : L →+* L} {G : W →ₛₗ[σ] W}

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

variable {L} {m : Dual ℤ N} (he : Function.Semiconj f (a (of (ofAdd m))) G)

include hx he in
/-- The rational span of an invariant submodule is preserved and
reflected by the semilinear extension of any character. Neither injectivity of
the localization map nor bijectivity of the action is required. -/
theorem comap_span_image_eq_of_forall_mem_invtSubmodule {S : Submodule K M}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) :
    (span L (f '' S)).comap G = span L (f '' S) := by
  rw [comap_eq_iff_forall_mem_of_isLocalizedModule K[T;T⁻¹]⁰ he]
  intro z
  have hm := map_character_eq_of_forall_mem_invtSubmodule
    (invariantSaturation hx ⟨S, hs⟩).property m
  have hb : Function.Bijective (a (of (ofAdd m))) := (isUnit_map_ofAdd a m).smul_bijective
  have hc := comap_map_eq_of_injective (f := a (of (ofAdd m))) hb.injective
    (invariantSaturation hx ⟨S, hs⟩).val
  rw [hm, ← comap_span_image_eq_invariantSaturation hx f L] at hc
  exact Submodule.ext_iff.mp hc z

/-- Rationalization of a torus-invariant submodule. -/
def invariantSpan (S : InvariantSubmodule a) : {V : Submodule L W // V.comap G = V} :=
  ⟨span L (f '' S.val), comap_span_image_eq_of_forall_mem_invtSubmodule hx f he S.property⟩

@[simp] theorem coe_invariantSpan (S : InvariantSubmodule a) :
    (invariantSpan hx f he S).val = span L (f '' S.val) := (rfl)

/-- A point of the rational span admits a numerator in the original submodule. -/
theorem mem_invariantSpan_iff (S : InvariantSubmodule a) {y : W} :
    y ∈ (invariantSpan hx f he S).val ↔
      ∃ z ∈ S.val, ∃ s : K[T;T⁻¹]⁰, IsLocalizedModule.mk' f z s = y := by
  simpa only [coe_invariantSpan, localized'_eq_span, coe_invariantLaurent, mem_invariantLaurent]
    using mem_localized' L K[T;T⁻¹]⁰ f (invariantLaurent hx S) y

@[simp↓] theorem map_mem_invariantSpan_iff (S : InvariantSubmodule a) (z : M) :
    f z ∈ (invariantSpan hx f he S).val ↔ z ∈ (invariantSaturation hx S).val := by
  rw [coe_invariantSpan]
  exact Submodule.ext_iff.mp (comap_span_image_eq_invariantSaturation hx f L S) z

@[simp] theorem invariantSpan_invariantSaturation (S : InvariantSubmodule a) :
    invariantSpan hx f he (invariantSaturation hx S) = invariantSpan hx f he S := by
  rw [← Subtype.val_inj, coe_invariantSpan, coe_invariantSpan,
    span_image_eq_iff_invariantSaturation_eq hx f, ClosureOperator.idempotent]

local notation "Stable" => {V : Submodule L W // V.comap G = V}

/-- Rational span and full preimage form a Galois insertion whenever
full preimages of stable submodules are torus-invariant. -/
def invariantSpanGIOfInvariantComap
    (hD : ∀ V : Stable, ∀ l,
      ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈ (a l).invtSubmodule) :
    GaloisInsertion (invariantSpan hx f he) (fun V ↦ InvariantSubmodule.comap f V.val (hD V)) := by
  apply GaloisConnection.toGaloisInsertion
  · intro S V
    exact span_image_le_iff
  · intro V
    change V.val ≤ (invariantSpan hx f he (InvariantSubmodule.comap f V.val (hD V))).val
    simpa only [coe_invariantSpan, InvariantSubmodule.coe_comap, localized'_eq_span,
      coe_restrictScalars] using ((localized'gi L K[T;T⁻¹]⁰ f).l_u_eq V.val).ge

end QPainleve.IntegralTorus
