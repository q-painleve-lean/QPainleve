/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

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

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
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

/-- A single separated filtration with positive shift forces adic separation
on every submodule bounded below for that filtration. In particular any one
endpoint suffices for the chart. -/
theorem isHausdorff_of_le_step {G : ℤ → Submodule R M} {P : Submodule R M} {s : ℤ}
    (hP : P ≤ G s) (ha : Antitone G) (hsep : ⨅ m, G m = ⊥)
    (hs : ∀ m, ∀ x ∈ G m, z • x ∈ G (m + 1)) :
    IsHausdorff (Ideal.span {z}) P := by
  refine isHausdorff_iff.mpr fun x hx ↦ Subtype.ext (show (x : M) = 0 from ?_)
  rw [← mem_bot R, ← hsep, mem_iInf]
  intro m
  let n := (m - s).toNat
  have he := SModEq.zero.mp (hx n)
  rw [Ideal.span_singleton_pow, mem_span_singleton_smul_top_iff] at he
  obtain ⟨y, rfl⟩ := he
  let T := algebraMap R (Module.End R M) z
  let H := fun k : ℕ ↦ G (s + k)
  have ht (k : ℕ) : (H k).map T ≤ H (k + 1) := by
    rintro _ ⟨v, hv, rfl⟩
    simpa only [T, Module.algebraMap_end_apply, H, Nat.cast_add, Nat.cast_one, ← add_assoc] using
      hs (s + k) v hv
  have hy : (y : M) ∈ H 0 := by simpa [H] using hP y.property
  have hn := Module.End.pow_apply_mem_of_map_le ht hy n
  unfold T H at hn
  rw [← map_pow, Module.algebraMap_end_apply, zero_add] at hn
  exact ha (by unfold n; omega) hn

end Submodule
