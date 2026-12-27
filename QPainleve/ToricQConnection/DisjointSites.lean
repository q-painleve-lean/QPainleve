/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Family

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

variable {ι R : Type*} [CommRing R] {q : Rˣ} {ξ : ι → Rˣ}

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
      obtain ⟨d, hd, he⟩ : ∃ d : ℕ, 0 < d ∧ k = d + l :=
        ⟨(k - l).toNat, by omega, by omega⟩
      rw [he, zpow_add, zpow_natCast, mul_assoc, Units.val_mul, Units.val_pow_eq_pow_val,
        ← sub_one_mul]
      exact (Units.isUnit_mul_units _ _).mpr (hq d hd)
    rcases lt_or_gt_of_ne (show m ≠ n by rintro rfl; contradiction) with h | h
    · exact IsUnit.sub_iff.mpr (hu n m h)
    · exact hu m n h
  · have hu := (Units.isUnit_units_mul (q ^ m) _).mpr (hξ i j hij (n - m))
    rwa [mul_sub, ← Units.val_mul, ← Units.val_mul, ← mul_assoc, ← zpow_add,
      add_sub_cancel] at hu

/-- The section ideals at finite positions of the given toric chart. -/
@[expose] def siteIdeal {A : Type*} [CommRing A] [Algebra R A] (x : A) (q : Rˣ) (ξ : ι → Rˣ)
    (p : ι × ℤ) : Ideal A :=
  Ideal.span {x - algebraMap R A ↑(q ^ p.2 * ξ p.1)}

/-- The ideals of a finite family of translated centres are pairwise coprime
in every coefficient algebra, including the Laurent chart. -/
theorem pairwise_siteIdeal {A : Type*} [CommRing A] [Algebra R A] (x : A)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j))) :
    Pairwise fun p t ↦ IsCoprime (siteIdeal x q ξ p) (siteIdeal x q ξ t) := by
  rintro ⟨i, m⟩ ⟨j, n⟩ h
  unfold siteIdeal
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply Ideal.eq_top_of_isUnit_mem _ _ ((isUnit_sub_translate hq hξ h).map (algebraMap R A))
  have he (z u : A) : z - u = x - u - (x - z) := (sub_sub_sub_cancel_left _ _ _).symm
  rw [map_sub, he (algebraMap R A ↑(q ^ m * ξ i)) (algebraMap R A ↑(q ^ n * ξ j))]
  exact Ideal.sub_mem _ (Ideal.mem_sup_right <| Ideal.subset_span (Set.mem_singleton _))
    (Ideal.mem_sup_left <| Ideal.subset_span (Set.mem_singleton _))

variable {A V : Type*} [CommRing A] [Algebra R A] [AddCommMonoid V] [Module A V]
    [DecidableEq ι] (x : A) (q : Rˣ) (ξ : ι → Rˣ)

/-- Every finite list of independent lattice changes, of either sign and with arbitrary
pole bounds, determines a unique simultaneous modification in the common ambient module. -/
theorem existsUnique_siteModification (s : Finset (ι × ℤ))
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j)))
    (L : Submodule A V) (M : ι × ℤ → Submodule A V)
    (hm : ∀ p ∈ s, IsModificationAlong (siteIdeal x q ξ p) L (M p)) :
    ∃! N, GluesModifications (siteIdeal x q ξ) s L M N :=
  existsUnique_gluesModifications (fun _ _ _ _ h ↦ pairwise_siteIdeal x hq hξ h) hm

/-- On any coefficient chart through a chosen translated centre every other section
is invertible. Therefore the image of the assembled lattice equals the prescribed
submodule image at that site. -/
theorem span_image_eq_site {s : Finset (ι × ℤ)} {L N : Submodule A V} {M : ι × ℤ → Submodule A V}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hξ : ∀ i j, i ≠ j → ∀ n : ℤ, IsUnit ((ξ i : R) - ↑(q ^ n * ξ j)))
    (h : GluesModifications (siteIdeal x q ξ) s L M N) {p : ι × ℤ} (hp : p ∈ s)
    {B W : Type*} [CommRing B] [Algebra A B] [AddCommMonoid W] [Module A W] [Module B W]
    [IsScalarTower A B W] (f : V →ₗ[A] W)
    (hx : algebraMap A B x = algebraMap A B (algebraMap R A ↑(q ^ p.2 * ξ p.1))) :
    span B (f '' N) = span B (f '' M p) := by
  refine h.span_image_eq_site f p hp fun j _ hj ↦ ?_
  have hu := isUnit_sub_translate hq hξ (show (p.1, p.2) ≠ (j.1, j.2) from hj.symm)
  rw [siteIdeal, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top, map_sub, hx,
    ← map_sub, ← map_sub]
  exact (hu.map (algebraMap R A)).map (algebraMap A B)

end QPainleve.FiniteOrbit
