/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Family
public import TauCeti.RingTheory.Jacobson.Basic
import QPainleve.Algebra.Ring.Units
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Assembling prescribed changes along disjoint finite sites

The unit tests for the multiplier and the marked orbits imply pairwise coprimality
of the section ideals for every finite choice of sites. This works over a test
ring with nilpotents. No choice of an ordering or a principal ideal domain is needed.
In particular one can impose different local lattices at the translates which occur
in a finite modification.
-/

public section

namespace QPainleve.FiniteOrbit

open Submodule

variable {ι R : Type*}

section Ring

variable [Ring R] {q : Rˣ} {ξ : ι → Rˣ}

/-- Geometric separation of the centres and aperiodicity of the multiplier, in
the form of unit tests over the base ring, separate any two labelled sites by a unit. -/
theorem isUnit_sub_translate
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j)))
    {i j : ι} {m n : ℤ} (hne : (i, m) ≠ (j, n)) :
    IsUnit (↑(q ^ m * ξ i) - (↑(q ^ n * ξ j) : R)) := by
  by_cases hij : i = j
  · subst j
    have hu (k l : ℤ) (hkl : l < k) :
        IsUnit (↑(q ^ k * ξ i) - (↑(q ^ l * ξ i) : R)) := by
      rw [Units.val_mul, Units.val_mul, ← sub_mul]
      exact (Units.isUnit_mul_units _ _).mpr (Units.isUnit_zpow_sub_zpow_of_lt hq k l hkl)
    rcases lt_or_gt_of_ne (show m ≠ n by rintro rfl; contradiction) with h | h
    · exact IsUnit.sub_iff.mpr (hu n m h)
    · exact hu m n h
  · have hu := (Units.isUnit_units_mul (q ^ m) _).mpr (hξ i j hij (n - m))
    rwa [mul_sub, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← zpow_add,
      add_sub_cancel] at hu

end Ring

variable [CommRing R] {q : Rˣ} {ξ : ι → Rˣ}

/-- The section ideals at finite positions of the given toric chart. -/
def siteIdeal {A : Type*} [CommRing A] [Algebra R A] (x : A) (q : Rˣ) (ξ : ι → Rˣ)
    (p : ι × ℤ) : Ideal A :=
  Ideal.span {x - algebraMap R A ↑(q ^ p.2 * ξ p.1)}

section Site

variable {A : Type*} [CommRing A] [Algebra R A] (x : A) (q : Rˣ) (ξ : ι → Rˣ)
    (p : ι × ℤ)

theorem siteIdeal_def :
    siteIdeal x q ξ p = Ideal.span {x - algebraMap R A ↑(q ^ p.2 * ξ p.1)} := by rfl

@[simp] theorem mem_siteIdeal_iff {a : A} :
    a ∈ siteIdeal x q ξ p ↔ x - algebraMap R A ↑(q ^ p.2 * ξ p.1) ∣ a := by
  rw [siteIdeal_def, Ideal.mem_span_singleton]

/-- Scalar extension carries each section ideal to the ideal at the same label. -/
theorem map_siteIdeal {B : Type*} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] :
    Ideal.map (algebraMap A B) (siteIdeal x q ξ p) =
      siteIdeal (algebraMap A B x) q ξ p := by
  rw [siteIdeal_def, siteIdeal_def, Ideal.map_span, Set.image_singleton, map_sub,
    ← IsScalarTower.algebraMap_apply]

end Site

/-- The ideals of a finite family of translated centres are pairwise coprime
in every coefficient algebra, including the Laurent chart. -/
theorem pairwise_siteIdeal {A : Type*} [CommRing A] [Algebra R A] (x : A)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j))) :
    Pairwise fun p t ↦ IsCoprime (siteIdeal x q ξ p) (siteIdeal x q ξ t) := by
  rintro ⟨i, m⟩ ⟨j, n⟩ h
  rw [siteIdeal_def, siteIdeal_def, Ideal.isCoprime_span_singleton_iff]
  simpa using
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_sub_translate hq hξ h)).map
      (Polynomial.aeval x).toRingHom

variable {A V : Type*} [CommRing A] [Algebra R A] [AddCommMonoid V] [Module A V]
    [DecidableEq ι] (x : A) (q : Rˣ) (ξ : ι → Rˣ)

/-- The prescribed local submodule is recovered on any chart where the chosen section
ideal maps into the Jacobson radical. This includes local rings along the section
and completions in its defining ideal. -/
theorem span_image_eq_site {s : Finset (ι × ℤ)} {L N : Submodule A V} {M : ι × ℤ → Submodule A V}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j)))
    (h : GluesModifications (siteIdeal x q ξ) s L M N) {p : ι × ℤ} (hp : p ∈ s)
    {B W : Type*} [CommRing B] [Algebra A B] [AddCommMonoid W] [Module A W] [Module B W]
    [IsScalarTower A B W] (f : V →ₗ[A] W)
    (hx : (siteIdeal x q ξ p).map (algebraMap A B) ≤ Ring.jacobson B) :
    span B (f '' N) = span B (f '' M p) := by
  refine h.span_image_eq_site f p hp fun j _ hj ↦ ?_
  have hu := isUnit_sub_translate hq hξ (show (p.1, p.2) ≠ (j.1, j.2) from hj.symm)
  rw [siteIdeal_def, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem] at hx
  rw [siteIdeal_def, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top, map_sub]
  rw [map_sub] at hx
  rw [← sub_add_sub_cancel (algebraMap A B x) (algebraMap A B (algebraMap R A ↑(q ^ p.2 * ξ p.1))),
    add_comm, TauCeti.Ring.isUnit_add_iff_of_mem_jacobson hx, ← map_sub, ← map_sub]
  exact (hu.map (algebraMap R A)).map (algebraMap A B)

end QPainleve.FiniteOrbit
