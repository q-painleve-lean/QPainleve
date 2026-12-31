/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Saturation
public import QPainleve.Algebra.Polynomial.Laurent.Finite
public import QPainleve.Algebra.Polynomial.Laurent.Span
public import QPainleve.ToricQConnection.Filtration.Opposite.Rational
import TauCeti.Algebra.Polynomial.Laurent.Noetherian

/-!
# Principal parts on the rational subspace of a vertical cut

A rational subspace determines a Laurent submodule at any pair of vertical
bounds by taking the full preimage there. Every Laurent submodule with
that rational span gives the same principal parts at nonvertical rows.
When the cut is finite over the Laurent ring, the difference on the cut
is a finite-dimensional quotient.
-/

public section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*}

section

variable [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {u : N} (hu : x u = 0) (r s : ℤ)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)

include he hx hu in
/-- The horizontal variable fixes every vertical cut, so its Laurent span
recovers precisely the original coefficient submodule. -/
theorem restrictScalars_span_inf_opposite :
    (span K[T;T⁻¹] (SetLike.coe (F u r ⊓ F (-u) s) : Set M)).restrictScalars K =
      F u r ⊓ F (-u) s := by
  rw [restrictScalars_span_laurent_eq_iff, hx]
  have hm := smul_inf_opposite he u x r s
  rw [hu, add_zero, sub_zero] at hm
  exact hm

end

section

variable [CommRing K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {u : N} (hu : x u = 0) (r s : ℤ)
    (hex : ∀ i, v i = u ∨ v i = -u → ⨆ n, P i n = ⊤)
    (hf : ∀ i n, (v i = u ∧ n < r) ∨ (v i = -u ∧ n < s) →
      Module.Finite K ((P i n).Subquotient (P i (n + 1))))
    (V : Submodule L W)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => span K[T;T⁻¹] (SetLike.coe (F u r ⊓ F (-u) s) : Set M)
local notation "U" => (H) ⊓ (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include ha he hx hu hex hf

/-- Rationalization of the full inverse image inside a vertical cut
returns the given subspace. -/
theorem span_image_inf_comap_of_opposite :
    span L (f '' ((U) : Submodule K[T;T⁻¹] M)) = V := by
  have hh : (↑(H) : Set M) = ↑((H).restrictScalars K) := rfl
  rw [coe_inf, hh, restrictScalars_span_inf_opposite he hx hu]
  exact span_image_inf_opposite_inter_preimage ha he hx f hu r s hex hf V

end

variable [Field K] {q : Kˣ}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {u : N} (hu : x u = 0) (r s : ℤ)
    (hex : ∀ i, v i = u ∨ v i = -u → ⨆ n, P i n = ⊤)
    (hf : ∀ i n, (v i = u ∧ n < r) ∨ (v i = -u ∧ n < s) →
      Module.Finite K ((P i n).Subquotient (P i (n + 1))))
    (V : Submodule L W)

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => span K[T;T⁻¹] (SetLike.coe (F u r ⊓ F (-u) s) : Set M)
local notation "U" => (H) ⊓ (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

variable {S : Submodule K[T;T⁻¹] M} (hS : span L (f '' S) = V)

include ha he hx hu hex hf

include hS in
/-- At every nonvertical row the two submodules give identical principal
parts, even if neither contains the other. -/
theorem map_mkQ_eq_map_mkQ_inf_comap_of_opposite {i : ι} (hi : x (v i) ≠ 0)
    (hex' : ⨆ n, P i n = ⊤) (n : ℤ) :
    (S.restrictScalars K).map (P i n).mkQ = ((U).restrictScalars K).map (P i n).mkQ := by
  apply map_mkQ_eq_of_span_image_eq_of_shift (ha i) hex' _ hi
    (hS.trans (span_image_inf_comap_of_opposite ha he hx f hu r s hex hf V).symm)
  rw [hx]
  exact (isRayEquivariant_def _ _ _).mp (he i) x

/-- For a finitely generated cut the finite-site loss is finite exactly
when the rational span of S contains the chosen subspace. Neither the
ambient module nor S needs to be finitely generated. -/
theorem finiteDimensional_subquotient_inf_comap_iff_of_opposite
    [Module.Finite K[T;T⁻¹] ↥(H)] :
    FiniteDimensional K (((U).restrictScalars K).Subquotient (S.restrictScalars K)) ↔
      V ≤ span L (f '' S) := by
  have : Module.Finite K[T;T⁻¹] ↥(U) :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : (U) ≤ (H)))
      (Submodule.inclusion_injective _)
  rw [finiteDimensional_subquotient_iff_finite_and_span_image_le _ _ f L,
    span_image_inf_comap_of_opposite ha he hx f hu r s hex hf V,
    and_iff_right (inferInstanceAs (Module.Finite K[T;T⁻¹] ((U).Subquotient S)))]

end QPainleve.IntegralTorus
