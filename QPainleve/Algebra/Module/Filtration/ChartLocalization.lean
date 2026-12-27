/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Filtration
import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Ideal.Operations

/-!
# Localizing a chart defined by simultaneous endpoint bounds

Work over the coordinate ring of one chart, with the module on the overlap
as ambient module. Multiplication by the parameter is invertible there.
-/

public section

open scoped Pointwise

namespace Submodule

variable {ι : Type*}

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {z : R}

/-- Inverting a parameter on the chart recovers the ambient module. Only
forward inclusions are required, and the set of endpoints may be empty. -/
theorem isLocalizedModule_away_iInf_of_exhaustive [Finite ι]
    (hz : Function.Bijective (fun x : M ↦ z • x)) (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hs : ∀ i n, ∀ x ∈ F i n, z • x ∈ F i (n + 1)) (h : ι → ℤ) :
    IsLocalizedModule.Away z (⨅ i, F i (h i)).subtype := by
  let S := Submonoid.powers z
  let f := LinearMap.id (R := R) (M := M)
  have : IsLocalizedModule S f := hz.isLocalizedModule_id_powers
  exact IsLocalizedModule.of_iInf_of_exhaustive S f ha hex
    (fun i n x hx ↦ ⟨⟨z, Submonoid.mem_powers _⟩, hs i n x hx⟩) h

end

section

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {z : R}

/-- Multiplication by a parameter of weight `b i` raises the simultaneous
bounds by the full vector of weights, at every precision. -/
theorem pow_smul_mem_intersectionStep_iff
    (hs : ∀ i n x, z • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (h : ι → ℤ) (n : ℕ) (x : M) :
    z ^ n • x ∈ intersectionStep F (h + n • b) ↔ x ∈ intersectionStep F h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc, ← ih]
    simp only [mem_intersectionStep, Pi.add_apply, hs]

end

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {z : R}

/-- The parameter-adic filtration equals the filtration by weighted bounds.
This identity also applies to an infinite family of endpoints. -/
theorem span_pow_smul_intersectionStep
    (hz : Function.Surjective (fun x : M ↦ z • x))
    (hs : ∀ i n x, z • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (h : ι → ℤ) (n : ℕ) :
    Ideal.span {z} ^ n • intersectionStep F h = intersectionStep F (h + n • b) := by
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul]
  ext y
  rw [mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (pow_smul_mem_intersectionStep_iff hs h n x).mpr hx
  · obtain ⟨x, rfl⟩ := hz.iterate n y
    rw [smul_iterate_apply]
    exact fun hx ↦ ⟨x, (pow_smul_mem_intersectionStep_iff hs h n x).mp hx, rfl⟩

/-- The submodule defining an adic quotient is obtained by imposing the
shifted bounds inside the original chart. -/
theorem span_pow_smul_top_intersectionStep
    (hz : Function.Surjective (fun x : M ↦ z • x))
    (hs : ∀ i n x, z • x ∈ F i (n + b i) ↔ x ∈ F i n) (h : ι → ℤ) (n : ℕ) :
    Ideal.span {z} ^ n • (⊤ : Submodule R (intersectionStep F h)) =
      (intersectionStep F (h + n • b)).comap (intersectionStep F h).subtype := by
  rw [← comap_subtype_smul, span_pow_smul_intersectionStep hz hs]

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If an ideal raises a separated filtration by one step, every submodule
bounded below for this filtration is adically separated. -/
theorem isHausdorff_of_le_step
    {I : Ideal R} {G : ℤ → Submodule R M} {P : Submodule R M}
    {s : ℤ} (hP : P ≤ G s) (ha : Antitone G) (hsep : ⨅ m, G m = ⊥)
    (hs : ∀ m, I • G m ≤ G (m + 1)) : IsHausdorff I P := by
  have hb (n : ℕ) : I ^ n • P ≤ G (s + n) := by
    let F : I.Filtration M := ⟨fun k ↦ G (s + k), fun k ↦ ha (by omega),
      fun k ↦ by simpa [add_assoc] using hs (s + k)⟩
    exact (smul_mono_right (I ^ n) hP).trans (show I ^ n • G s ≤ G (s + n) by
      simpa [F] using F.pow_smul_le n 0)
  refine isHausdorff_iff.mpr fun x hx ↦ Subtype.ext (show (x : M) = 0 from ?_)
  rw [← mem_bot R, ← hsep, mem_iInf]
  intro m
  let n := (m - s).toNat
  exact ha (show m ≤ s + n by unfold n; omega) (hb n
    ((mem_smul_top_iff _ _ _).mp (SModEq.zero.mp (hx n))))

end Submodule
