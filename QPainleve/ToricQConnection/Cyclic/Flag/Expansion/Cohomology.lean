/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Diagonal
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Cohomology
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.FinitePresentation
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial

/-!
# Uniform cohomology bounds from cyclic expansions

A one-sided relaxation makes the sum of the two modules of admissible
sections equal to the full Laurent module. Any polynomial lattices
containing these modules give a bundle with universally vanishing first
cohomology. The bound is uniform in the intermediate flag positions.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule Module

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R : Type u} {ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    {W : Type u} [AddCommGroup W] [Module R W]
    [Finite ι] {f : ∀ i, W →ₗ[R] M i} (e : ι → Prop)

local notation "P(" i "," n "," j ")" => expansionStep (D i) (f i) n j

variable {T : W ≃ₗ[R] W}
    (h₀ : ∀ i, e i → ∀ x, f i (T x) = (unitX : R⸨X⸩ˣ) • f i x)
    (h₁ : ∀ i, ¬e i → ∀ x, f i (T x) = (unitX : R⸨X⸩ˣ)⁻¹ • f i x)
    (hm : span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : {i // ¬e i} ↦ M i.val)
      (fun i ↦ f i.val))) = ⊤)

variable [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]

local notation "E(" K ")" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle K)

include h₀ h₁ hm in
/-- Uniform vanishing for the bundles of simultaneous cuts. At infinity
one may keep the initial bound. One integer works for every looser cut,
all flag positions and all coefficient algebras. The positive expansions
need not span and the chart bounds may be inclusions. -/
theorem exists_subsingleton_cohomology_one_of_expansionStep (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W),
      (∀ x, (∀ i, e i → x ∈ P(i,l i,s i)) → x ∈ K.chart 0) →
      (∀ x, (∀ i, ¬e i → x ∈ P(i,l i,s i)) → x ∈ K.chart 1) →
      Module.Finite R (Cohomology E(K) 0) ∧ Module.Projective R (Cohomology E(K) 0) ∧
        Subsingleton (Cohomology E(K) 1) ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
          Function.Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
            E(K) 0) ∧ Subsingleton (Cohomology
              ((Scheme.Modules.pullback (baseChangeProjection R S)).obj E(K)) 1) := by
  obtain ⟨n, hn⟩ := exists_sup_intersectionStep_expansionStep_eq_top D e h₀ h₁ hm c (fun _ ↦ 0)
  refine ⟨n, fun l h g s K hu hv ↦ ?_⟩
  have H : Subsingleton (Cohomology E(K) 1) := by
    rw [K.subsingleton_cohomology_one_iff_sup_baseChart_eq_top]
    apply top_unique
    rw [← hn]
    refine sup_le_sup (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine (K.mem_baseChart _).mpr (hu x fun i hi ↦ ?_)
      exact (D i).expansionStep_monotone _ _ (Fin.zero_le (s i))
        ((D i).expansionStep_antitone _ _ (h i hi)
          ((mem_intersectionStep _).mp hx ⟨i, hi⟩))
    · refine (K.mem_baseChart _).mpr (hv x fun i hi ↦ ?_)
      exact (D i).expansionStep_monotone _ _ (Fin.zero_le (s i))
        ((D i).expansionStep_antitone _ _ (g i hi)
          ((mem_intersectionStep _).mp hx ⟨i, hi⟩))
  obtain ⟨hf, hp, hb⟩ :=
    finite_projective_cohomology_zero_and_baseChange_of_subsingleton_cohomology_one R K.bundle H
  exact ⟨hf, hp, H, hb⟩

local notation "row(" s ")" => fun i n ↦ P(i,n,s i)

include h₀ h₁ hm in
/-- The intersection of the cyclic cuts is finite projective whenever
the cuts are sufficiently loose and their two chart conditions are exact.
This does not require the Laurent span at zero to split. -/
theorem exists_finite_projective_intersectionStep_of_expansionStep
    (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W),
      (∀ x, (∀ i, e i → x ∈ P(i,l i,s i)) ↔ x ∈ K.chart 0) →
      (∀ x, (∀ i, ¬e i → x ∈ P(i,l i,s i)) ↔ x ∈ K.chart 1) →
      Module.Finite R (intersectionStep (row(s)) l) ∧
      Module.Projective R (intersectionStep (row(s)) l) := by
  obtain ⟨n, hn⟩ := exists_subsingleton_cohomology_one_of_expansionStep D e h₀ h₁ hm c
  refine ⟨n, fun l h g s K hu hv ↦ ?_⟩
  obtain ⟨hf, hp, _⟩ := hn l h g s K (fun x ↦ (hu x).mp) (fun x ↦ (hv x).mp)
  let a := K.cohomologyZeroEquivKer (fun i ↦ P(i,l i,s i)) e hu hv
  rw [← ker_filtrationDiagonal, filtrationDiagonal_def]
  exact ⟨Module.Finite.equiv a, Module.Projective.of_equiv a⟩

include h₀ h₁ hm in
/-- The hypotheses on a starting cut for the transverse construction
follow from expansion at the two ends. A single bound gives surjectivity
and a finite projective intersection for every looser cut realized by
polynomial charts. No decomposition of the torus module over the base
is used. -/
theorem exists_surjective_filtrationDiagonal_and_finite_projective_intersectionStep
    (hp : let H := span R⸨X⸩ (Set.range (LinearMap.pi (φ := fun i : Subtype e ↦ M i.val)
      (fun i ↦ f i.val)))
      H = Submodule.pi Set.univ (fun i ↦ H.map (LinearMap.proj i)))
    (c : ι → ℤ) :
    ∃ n : ℕ, ∀ l : ι → ℤ, (∀ i, e i → l i ≤ c i - n) → (∀ i, ¬e i → l i ≤ c i) →
      ∀ (s : ∀ i, Fin (r i + 1)) (K : PolynomialLattices R W),
      (∀ x, (∀ i, e i → x ∈ P(i,l i,s i)) ↔ x ∈ K.chart 0) →
      (∀ x, (∀ i, ¬e i → x ∈ P(i,l i,s i)) ↔ x ∈ K.chart 1) →
      Function.Surjective (filtrationDiagonal (row(s)) l) ∧
        Module.Finite R (intersectionStep (row(s)) l) ∧
        Module.Projective R (intersectionStep (row(s)) l) := by
  obtain ⟨n, hn⟩ := exists_forall_surjective_filtrationDiagonal_expansionStep D e h₀ h₁ hp hm c
  obtain ⟨k, hk⟩ := exists_finite_projective_intersectionStep_of_expansionStep D e h₀ h₁ hm c
  refine ⟨max n k, fun l h g s K hu hv ↦ ⟨hn l (fun i hi ↦ ?_) g s, ?_⟩⟩
  · exact (h i hi).trans (sub_le_sub_left (Int.ofNat_le.mpr (le_max_left n k)) _)
  exact hk l (fun i hi ↦
    (h i hi).trans (sub_le_sub_left (Int.ofNat_le.mpr (le_max_right n k)) _)) g s K hu hv

end QPainleve.ToricQConnection.CyclicEndFlag
