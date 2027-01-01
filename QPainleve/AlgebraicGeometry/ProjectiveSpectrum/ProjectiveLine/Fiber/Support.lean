/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Hilbert
import QPainleve.RingTheory.Flat.FaithfullyFlat.Finite
import QPainleve.RingTheory.Flat.FaithfullyFlat.Noncommutative
import QPainleve.RingTheory.Flat.FaithfullyFlat.Support

/-!
# Support and faithfulness of high twisted sections

A test algebra can miss components where the bundle has rank zero. To
test faithful flatness after scalar extension, it suffices to check the
rank on the part of the spectrum seen by the test algebra.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Module TensorProduct Filter AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R))

local notation "𝒪(" A "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) n
local notation "M(" n ")" => Cohomology (E.obj ⊗ 𝒪(R,n)) 0
local notation "Eₛ(" S ")" =>
  Functor.obj (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R S)) E

local notation "r(" n ")" => rankAtStalk (R := R) M(n)

/-- The high twisted sections have positive stalk rank precisely on the
positive-rank locus of the bundle. There the section rank is at least
the bundle rank. -/
theorem eventually_fiberRank_le_rankAtStalk_and_eq_zero_iff :
    ∀ᶠ n : ℤ in atTop, ∀ p : PrimeSpectrum R,
      fiberRank E p ≤ r(n) p ∧ (r(n) p = 0 ↔ fiberRank E p = 0) := by
  have he := eventually_rankAtStalk_cohomology_zero_add_one E
  filter_upwards [(tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually he,
    eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E] with n hn h
  intro p
  have ha := hn p
  rw [show id n + -1 + 1 = n by simp] at ha
  have hl : fiberRank E p ≤ r(n) p := by
    rw [ha]
    exact Nat.le_add_left _ _
  refine ⟨hl, fun hz ↦ Nat.eq_zero_of_le_zero (hl.trans_eq hz), fun hz ↦ ?_⟩
  have hp := h p
  rw [fiberDegree_eq_zero_of_fiberRank_eq_zero E p hz, hz, Nat.cast_zero,
    zero_mul, zero_add] at hp
  exact_mod_cast hp

/-- After arbitrary scalar extension, the support of the same high
section module is exactly the positive-rank locus on the new base. -/
theorem eventually_support_tensorProduct_cohomology_zero :
    ∀ᶠ n : ℤ in atTop, ∀ (S : Type u) [CommRing S] [Algebra R S],
      Module.support S (S ⊗[R] M(n)) = {q | 0 < fiberRank Eₛ(S) q} := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E,
    eventually_fiberRank_le_rankAtStalk_and_eq_zero_iff E] with n hn h
  obtain ⟨_, _, -⟩ := hn
  intro S _ _
  ext q
  rw [← rankAtStalk_pos_iff_mem_support, rankAtStalk_baseChange, Set.mem_ofPred_eq,
    fiberRank_pullback, Nat.pos_iff_ne_zero, Nat.pos_iff_ne_zero, ne_eq, ne_eq, (h _).2]

/-- Over any test algebra, high sections detect every scalar exactly
when the bundle has positive rank over every point of the new base.
This also characterizes faithful flatness. -/
theorem eventually_faithfulSMul_tensorProduct_cohomology_zero_iff :
    ∀ᶠ n : ℤ in atTop, ∀ (S : Type u) [CommRing S] [Algebra R S],
      (FaithfulSMul S (S ⊗[R] M(n)) ↔ ∀ q, 0 < fiberRank Eₛ(S) q) ∧
      (FaithfullyFlat S (S ⊗[R] M(n)) ↔ ∀ q, 0 < fiberRank Eₛ(S) q) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E,
    eventually_support_tensorProduct_cohomology_zero E] with n hn h
  obtain ⟨_, _, -⟩ := hn
  intro S _ _
  have he : FaithfullyFlat S (S ⊗[R] M(n)) ↔ ∀ q, 0 < fiberRank Eₛ(S) q := by
    rw [FaithfullyFlat.iff_support_eq_univ, h, Set.eq_univ_iff_forall]
    rfl
  exact ⟨⟨fun _ ↦ he.mp FaithfullyFlat.of_finite_of_faithfulSMul,
    fun hp ↦ by
      have := he.mpr hp
      exact FaithfullyFlat.faithfulSMul_of_module S (S ⊗[R] M(n))⟩, he⟩

end TauCeti.AlgebraicGeometry.projectiveLine
