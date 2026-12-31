/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Rational
public import QPainleve.Algebra.QuantumTorus.Ray.Matching
import TauCeti.LinearAlgebra.Span.Basic

/-! # Interval and uniqueness criteria for matching intersections -/

public section

open scoped nonZeroDivisors
open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K M : Type*} [CommSemiring K] {q : Kˣ}
    [AddCommMonoid M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {u : N} {A B : ℤ → Submodule K M}
    (hp : IsRayEquivariant a u A) (hq : IsRayEquivariant a (-u) B)
    {m : Dual ℤ N} (hm : m u = 1)

local notation "H" => A 0 ⊓ B 0

section

variable {R L W : Type*} [Semiring R] [Semiring L] [SMul K R] [SMul R L]
    [Module R M] [IsScalarTower K R M] [AddCommMonoid W] [Module R W] [Module L W]
    [IsScalarTower R L W] (f : M →ₗ[R] W) (V : Submodule L W)
    (hD : ∀ l, ((V.restrictScalars R).comap f).restrictScalars K ∈ (a l).invtSubmodule)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars R V))

include hp hq hm hD in
/-- Invariant representatives with full central intersection form an interval
whenever that intersection spans the target submodule. -/
theorem mem_Icc_matchingIntersections_iff
    (hspan : span L (f '' (↑((H) ⊓ (D)) : Set M)) = V) (S : InvariantSubmodule a) :
    S.val ∈ Set.Icc (matchingIntersections A B (D)) (D) ↔
      span L (f '' S.val) = V ∧ (H) ⊓ S.val = (H) ⊓ (D) := by
  have hi := isLeast_matchingIntersections hp hq hD hm
  constructor
  · rintro ⟨hl, hr⟩
    have hc := hi.1.2.trans hl
    exact ⟨le_antisymm (span_image_le_iff.mpr fun _ hx ↦ hr hx)
      (hspan.ge.trans (span_mono (Set.image_mono hc))),
      le_antisymm (inf_le_inf_left _ hr) (le_inf inf_le_left hc)⟩
  · rintro ⟨hs, hc⟩
    exact ⟨hi.2 ⟨S.property, hc.ge.trans inf_le_right⟩,
      fun _ hx ↦ span_image_le_iff.mp hs.le _ hx⟩

include hp hq hm hD in
/-- Adjacent covering selects the generated representative uniquely.
The rows need only exhaust the full preimage. -/
theorem eq_matchingIntersections_iff [IsModularLattice (Submodule K M)]
    (hspan : span L (f '' (↑((H) ⊓ (D)) : Set M)) = V)
    (ha : Antitone A) (hb : Antitone B)
    (ht : (D) ≤ ⨆ j, A j) (ht' : (D) ≤ ⨆ j, B j)
    (S : InvariantSubmodule a) :
    S.val = matchingIntersections A B (D) ↔ span L (f '' S.val) = V ∧
      (H) ⊓ S.val = (H) ⊓ (D) ∧
      (A 1 ⊓ S.val) ⊔ (B 0 ⊓ S.val) = S.val := by
  have hi := mem_Icc_matchingIntersections_iff hp hq hm f V hD hspan S
  have hj := isGreatest_matchingIntersections hp hq hD hm ha hb ht ht'
  constructor
  · intro hs
    obtain ⟨hl, hh⟩ := hi.mp (by rw [hs]; exact Set.left_mem_Icc.mpr hj.1.1)
    exact ⟨hl, hh, by rw [hs]; exact hj.1.2.2⟩
  · rintro ⟨hl, hh, hc⟩
    obtain ⟨hle, hge⟩ := hi.mpr ⟨hl, hh⟩
    exact le_antisymm (hj.2 ⟨hge, S.property, hc⟩) hle

end

variable {x : Dual ℤ N} [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module K[T;T⁻¹] W]
    (f : M →ₗ[K[T;T⁻¹]] W) [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {L : Type*} [CommSemiring L] [Algebra K[T;T⁻¹] L] [IsLocalization K[T;T⁻¹]⁰ L]
    [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    (V : Submodule L W)
    (hD : ∀ l, ((V.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈ (a l).invtSubmodule)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] V))

include hp hq hm hD in
/-- For Laurent localization, the central intersection can be tested against
the saturation of the representative itself. -/
theorem eq_matchingIntersections_iff_of_isLocalizedModule [IsModularLattice (Submodule K M)]
    (hspan : span L (f '' (↑((H) ⊓ (D)) : Set M)) = V)
    (ha : Antitone A) (hb : Antitone B)
    (ht : (D) ≤ ⨆ j, A j) (ht' : (D) ≤ ⨆ j, B j)
    (S : InvariantSubmodule a) :
    S.val = matchingIntersections A B (D) ↔ span L (f '' S.val) = V ∧
      (H) ⊓ S.val = (H) ⊓ (invariantSaturation hx S).val ∧
      (A 1 ⊓ S.val) ⊔ (B 0 ⊓ S.val) = S.val := by
  rw [eq_matchingIntersections_iff hp hq hm f V hD hspan ha hb ht ht' S]
  refine and_congr_right fun hs ↦ ?_
  rw [← comap_span_image_eq_invariantSaturation hx f L, hs]

end QPainleve.IntegralTorus
