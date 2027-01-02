/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.QuantumTorus.Oriented.Rational
import QPainleve.Algebra.Module.Filtration.Orbit.Saturation
import TauCeti.LinearAlgebra.Span.Basic

/-! # Principal parts along rays under rational saturation -/

public section

open Module Submodule

namespace QPainleve.IntegralTorus
open scoped nonZeroDivisors
open Multiplicative TauCeti TwistedMonoidAlgebra LaurentPolynomial

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {V : Submodule L W} {S : Submodule K M}
    (hs : ∀ l, S ∈ (a l).invtSubmodule) (hV : span L (f '' S) = V)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include ha he hex hx hs hV in
/-- An invariant representative lies in the preimage of its rational span.
Their principal parts agree at every cut on each ray moved by the Laurent variable. -/
theorem le_and_map_mkQ_eq_of_invariant_span (n : ℤ) :
    S ≤ (D) ∧ ∀ i, x (v i) ≠ 0 → S.map (P i n).mkQ = (D).map (P i n).mkQ := by
  refine ⟨fun _ hy ↦ span_image_le_iff.mp hV.le _ hy, fun i hi ↦ ?_⟩
  rw [← hV, comap_span_image_eq_invariantSaturation hx f L ⟨S, hs⟩,
    coe_invariantSaturation]
  symm
  simpa only [restrictScalars_invariantLaurent] using
    map_mkQ_saturation_eq_of_shift (ha i) (hex i)
      (by rw [hx]; exact (isRayEquivariant_def _ _ _).mp (he i) x) hi
      (invariantLaurent hx ⟨S, hs⟩) n

end QPainleve.IntegralTorus
