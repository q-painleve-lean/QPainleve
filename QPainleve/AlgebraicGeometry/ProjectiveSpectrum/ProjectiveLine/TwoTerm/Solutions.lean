/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Bilinear
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Support
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwoTerm.Geometric
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import QPainleve.RingTheory.FittingIdeal.Kernel.Local
import QPainleve.LinearAlgebra.Span.Generator
import QPainleve.RingTheory.FittingIdeal.Kernel.Generator
import QPainleve.RingTheory.FittingIdeal.Kernel.Surjective
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Evaluation
import TauCeti.Algebra.Group.Action.Faithful

/-!
# The solution line of a system of bundle maps on the projective line

The zeroth Fitting ideal of the cokernel of the transposed system decides
local existence of invertible solutions on the test algebra, including its
nilpotents. Over this locus the kernel is an invertible module, and a
global isomorphism requires its triviality.
-/

public section

open CategoryTheory Module TensorProduct AlgebraicGeometry TauCeti MonoidalCategory
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent TauCeti.FunctorOfPoints

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

local notation "G(" S ")" => pullback (baseChangeProjection R S)

local notation "Sol(" d "," S ")" => LinearMap.ker (LinearMap.baseChange S d)
local notation "I(" d ")" => fittingIdeal R (Dual R P ⧸ LinearMap.range (LinearMap.dualMap d)) 0

/-- The Fitting ideal detects local isomorphisms, with the solution line
recording the obstruction to a global isomorphism. -/
structure IsIsoLocus
    (d : P →ₗ[R] Q) [Module.Finite R (Dual R P ⧸ LinearMap.range d.dualMap)]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Sol(d,T) → ((G(T)).obj E.obj ⟶ (G(T)).obj F.obj))
    (S : Type u) [CommRing S] [Algebra R S] : Prop where
  /-- The actual module of solutions is a line on the closed locus. -/
  invertible_ker : I(d) ≤ RingHom.ker (algebraMap R S) → Module.Invertible S Sol(d,S)
  /-- Isomorphisms are exactly the generators on the closed locus. -/
  isIso_iff (x : Sol(d,S)) :
    IsIso (e S x) ↔ I(d) ≤ RingHom.ker (algebraMap R S) ∧ Submodule.span S {x} = ⊤
  /-- A global isomorphism exists on the locus precisely when the line is trivial. -/
  exists_isIso_iff :
    (∃ x, IsIso (e S x)) ↔ I(d) ≤ RingHom.ker (algebraMap R S) ∧ Module.Free S Sol(d,S)
  /-- The Fitting ideal cuts out existence after one faithfully flat extension
  of finite presentation. -/
  hasFppfWitness_iff :
    HasFppfWitness (R := R) (fun T _ _ ↦ ∃ x, IsIso (e T x)) S ↔ I(d) ≤ RingHom.ker (algebraMap R S)
  /-- One can equally use a finite principal open cover. -/
  exists_finset_iff :
    (∃ s : Finset S, Ideal.span (s : Set S) = ⊤ ∧
      ∀ r ∈ s, ∃ x, IsIso (e (Localization.Away r) x)) ↔ I(d) ≤ RingHom.ker (algebraMap R S)

/-- An invertible evaluated solution trivializes the whole kernel, including
solutions whose evaluations are not invertible. -/
theorem IsIsoLocus.bijective_toSpanSingleton
    {d : P →ₗ[R] Q} [Module.Finite R (Dual R P ⧸ LinearMap.range d.dualMap)]
    {e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Sol(d,T) → ((G(T)).obj E.obj ⟶ (G(T)).obj F.obj)}
    {S : Type u} [CommRing S] [Algebra R S] (h : IsIsoLocus (E := E) (F := F) d e S)
    {x : Sol(d,S)} (hx : IsIso (e S x)) :
    Function.Bijective (LinearMap.toSpanSingleton S Sol(d,S) x) := by
  obtain ⟨hl, hg⟩ := (h.isIso_iff x).mp hx
  have := h.invertible_ker hl
  exact LinearMap.bijective_toSpanSingleton_iff.mpr hg

/-- Two invertible solutions differ by a unique unit because both
generate the same faithful solution module. -/
theorem IsIsoLocus.existsUnique_smul_eq
    {d : P →ₗ[R] Q} [Module.Finite R (Dual R P ⧸ LinearMap.range d.dualMap)]
    {e : ∀ (T : Type u) [CommRing T] [Algebra R T],
      Sol(d,T) → ((G(T)).obj E.obj ⟶ (G(T)).obj F.obj)}
    {S : Type u} [CommRing S] [Algebra R S] (h : IsIsoLocus (E := E) (F := F) d e S)
    (x y : Sol(d,S)) (hx : IsIso (e S x)) (hy : IsIso (e S y)) :
    ∃! c : Sˣ, c • x = y := by
  have := h.invertible_ker ((h.isIso_iff x).mp hx).1
  exact Submodule.existsUnique_units_smul_eq_of_span_singleton_eq_top
    (LinearMap.bijective_toSpanSingleton_iff.mp (h.bijective_toSpanSingleton hx))
    ((h.isIso_iff y).mp hy).2

variable [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

/-- A homogeneous family of maps on the solutions of a linear system has a
closed local isomorphism locus if every nonzero geometric solution is invertible.
One only needs the geometric and rank hypotheses above the given test algebra.
On this locus a solution gives an isomorphism exactly when it generates the
kernel. Any two such solutions differ by a unique unit. -/
theorem isIsoLocus_of_isIso_of_ne_zero
    (d : P →ₗ[R] Q)
    (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
      LinearMap.ker (d.baseChange S) → ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker (d.baseChange S))
      (y : LinearMap.ker (d.baseChange T)),
      y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
        (baseChangeProjection R T) w w = e T y)
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) x, e S (s • x) = s • e S x)
    (S : Type u) [CommRing S] [Algebra R S]
    (hpos : ∀ q : PrimeSpectrum S, 0 < fiberRank F (PrimeSpectrum.comap (algebraMap R S) q))
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K] (x : Sol(d,K)), x ≠ 0 → IsIso (e K x)) :
    IsIsoLocus (E := E) (F := F) d e S := by
  obtain ⟨n, hn', hf⟩ :=
    ((eventually_exists_baseChange₂_eq_pullbackTwistedCohomologyMap
      (E := E) (F := F) d e hn hs).and
      (eventually_faithfulSMul_tensorProduct_cohomology_zero_iff F)).exists
  obtain ⟨h₀, h₁, h₂, h₃, b, he⟩ := hn'
  have := (hf S).1.mpr fun q ↦ by rw [fiberRank_pullback]; exact hpos _
  have hb (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K] (y : K ⊗[R] P) (hy : y ∈ Sol(d,K)) (hne : y ≠ 0) :
      Function.Bijective (b.baseChange₂ K y) := by
    obtain ⟨_, _, h⟩ := he K
    exact (h ⟨y, hy⟩).2.1 (hi K _ fun hz ↦ hne (congrArg Subtype.val hz))
  have hd (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K] : finrank K Sol(d,K) ≤ 1 := by
    have := (hf K).1.mpr fun q ↦ by
      rw [fiberRank_pullback, IsScalarTower.algebraMap_eq R S K, PrimeSpectrum.comap_comp_apply]
      exact hpos _
    rcases subsingleton_or_nontrivial Sol(d,K) with h | h
    · rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _
    obtain ⟨x, hx⟩ := exists_ne (0 : Sol(d,K))
    let ev := (b.baseChange₂ K).comp (Sol(d,K)).subtype
    have hbij (z : Sol(d,K)) (hz : z ≠ 0) : Function.Bijective (ev z) :=
      hb K _ z.property fun eq ↦ hz (Subtype.ext eq)
    let W := Cohomology (F.obj ⊗ Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) 0
    have : Nontrivial (K ⊗[R] W) :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦
        not_subsingleton K (FaithfulSMul.subsingleton K (K ⊗[R] W))
    have := (hbij x hx).2.nontrivial
    exact d.finrank_ker_baseChange_le_one_of_bijective_apply K (ev := ev) hbij
  have he' (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
      (x : Sol(d,T)) : IsIso (e T x) ↔ Function.Bijective (b.baseChange₂ T x.val) := by
    obtain ⟨_, _, h⟩ := he T
    refine ⟨(h x).2.1, fun hbij ↦ (h x).2.2 (fun t ↦ ?_) hbij.2⟩
    let q : PrimeSpectrum T := (projectiveLine T ↘ Spec (.of T)) t
    have := (hf T).1.mpr fun p ↦ by
      rw [fiberRank_pullback, IsScalarTower.algebraMap_eq R S T, PrimeSpectrum.comap_comp_apply]
      exact hpos _
    have hI := d.fittingIdeal_coker_dualMap_le_ker_of_surjective_apply T T
      (b.baseChange₂ T) x.property hbij.2
    have hq := fiberRank_eq_and_fiberDegree_eq_of_fittingIdeal_le (E := E) (F := F)
      d S (fun K _ _ _ _ _ hK ↦ by
        obtain ⟨z, hz⟩ := exists_ne (0 : Sol(d,K))
        have := hi K z hz
        exact ⟨asIso (e K z)⟩) (PrimeSpectrum.comap (algebraMap S T) q) (by
          rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
          exact hI.trans (Ideal.comap_mono bot_le))
    have hr := hq.1
    rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq,
      ← fiberRank_pullback E T, ← fiberRank_pullback F T] at hr
    simpa only [q, fiberRank_apply, FiniteLocallyFreeSheaf.rank_pullback_apply] using hr.le
  have hIso (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
      (∃ x, IsIso (e T x)) ↔ ∃ x ∈ Sol(d,T), Function.Bijective (b.baseChange₂ T x) := by
    simp only [he', Subtype.exists, exists_prop]
  refine ⟨d.invertible_ker_baseChange_of_geometric S hd, fun x ↦ ?_, ?_, ?_, ?_⟩
  · rw [he', d.bijective_baseChange₂_apply_iff_surjective b S hd hb,
      d.surjective_baseChange₂_apply_iff b S hd hb]
  · exact (hIso S).trans
      (d.exists_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker_and_free b S hd hb)
  · rw [hasFppfWitness_iff]
    simp only [hIso]
    exact d.exists_fppf_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker b S hd hb
  · simp only [hIso]
    exact d.exists_finset_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker b S hd hb

end TauCeti.AlgebraicGeometry.projectiveLine
