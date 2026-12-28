/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import QPainleve.LinearAlgebra.End.CoefficientSeparation
import TauCeti.RingTheory.Ideal.Extended

/-! # Ideals invariant under a Laurent rescaling -/

public section

open LaurentPolynomial

namespace Ideal

section

variable {R : Type*} [CommRing R] {q : Rˣ} {I : Ideal (LaurentPolynomial R)}
    (hi : Set.MapsTo (rescale R q) I I)

include hi

/-- A separated weight of a Laurent polynomial in an invariant ideal has
its coefficient in the contraction of the ideal to the base ring. -/
theorem C_coeff_mem_of_rescale {f : LaurentPolynomial R} (hf : f ∈ I) (i : ℤ)
    (hu : ∀ k : ℤ, k ≠ i → f.coeff k ≠ 0 → IsUnit ((↑(q ^ i) : R) - ↑(q ^ k))) :
    C (f.coeff i) ∈ I := by
  let e (i : ℤ) := LaurentPolynomial.lcoeff (R := R) R i
  obtain ⟨g, hg, he⟩ := Module.End.exists_isolating_vector
    (P := I.restrictScalars R) (e := e) (D := fun _ : Unit ↦ (rescale R q).toLinearMap)
    (c := fun _ j ↦ (↑(q ^ j) : R)) (fun _ _ h ↦ hi h)
    (fun _ j x _ ↦ by simp [e, LaurentPolynomial.lcoeff_apply, coeff_rescale]) i f hf
    (by simp only [e, LaurentPolynomial.lcoeff_apply]; exact f.coeff.hasFiniteSupport)
    (fun k hk h ↦ ⟨(), hu k hk (by simpa only [e, LaurentPolynomial.lcoeff_apply] using h)⟩)
  have heq : g = C (f.coeff i) * T i := by
    ext k
    simpa [e, LaurentPolynomial.lcoeff_apply, Pi.single_apply, coeff_C_mul_T, eq_comm] using
      congrFun he k
  exact (I.mul_unit_mem_iff_mem (isUnit_T i)).mp (heq ▸ (show g ∈ I from hg))

/-- If all differences between distinct weights are units, every invariant
ideal is extended from the coefficient ring. -/
theorem map_comap_C_of_rescale
    (hu : Pairwise fun i j : ℤ ↦ IsUnit ((↑(q ^ i) : R) - ↑(q ^ j))) :
    (I.comap C).map C = I := by
  refine le_antisymm (Ideal.map_comap_le) ?_
  intro f hf
  change f ∈ (I.comap C).map (algebraMap R (LaurentPolynomial R))
  rw [Ideal.mem_map_algebraMap_iff, AddMonoidAlgebra.mem_ideal_smul_top_iff]
  exact fun i ↦ C_coeff_mem_of_rescale hi hf i (fun _ h _ ↦ hu h.symm)

end

/-- At any nonzero period, the binomial cutting out the corresponding roots
of unity generates a proper nonzero invariant ideal. -/
theorem span_T_sub_one_of_period {R : Type*} [CommRing R] [Nontrivial R]
    {q : Rˣ} {n : ℤ} (hn : n ≠ 0) (hq : q ^ n = 1) :
    let J := Ideal.span {(T n - 1 : R[T;T⁻¹])}
    J ≠ ⊥ ∧ J ≠ ⊤ ∧ Set.MapsTo (rescale R q) J J := by
  intro J
  have ht : (T n - 1 : R[T;T⁻¹]) ≠ 0 := by
    simpa only [T_zero] using T_sub_T_ne_zero (R := R) hn
  refine ⟨?_, ?_, ?_⟩
  · exact fun he ↦ ht (show T n - 1 ∈ (⊥ : Ideal R[T;T⁻¹]) from
      he ▸ (show T n - 1 ∈ J from Ideal.mem_span_singleton_self _))
  · have hJ : J ≤ RingHom.ker (TauCeti.laurentEval (R := R) (1 : Rˣ)).toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp
    exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) hJ
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, map_sub, map_one, rescale_T, hq, Units.val_one, map_one, one_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

variable {K : Type*} [Field K] {q : Kˣ} {I : Ideal (LaurentPolynomial K)}

/-- A nonzero ideal stable under rescaling by a unit of infinite order
is the unit ideal over any field. -/
theorem eq_top_of_rescale (hq : ¬ IsOfFinOrder q)
    (hi : Set.MapsTo (rescale K q) I I) (hne : I ≠ ⊥) : I = ⊤ := by
  have he := map_comap_C_of_rescale hi fun i j hij ↦ isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr fun h ↦ hij (injective_zpow_iff_not_isOfFinOrder.mpr hq (Units.ext h)))
  rcases Ideal.eq_bot_or_top (I.comap C) with h | h
  · rw [h, Ideal.map_bot] at he
    exact (hne he.symm).elim
  · rw [h, Ideal.map_top] at he
    exact he.symm

/-- Rescaling is simple on Laurent ideals exactly at infinite order, already
for one-sided invariance. -/
theorem rescale_simple_iff :
    (∀ J : Ideal K[T;T⁻¹], Set.MapsTo (rescale K q) J J → J ≠ ⊥ → J = ⊤) ↔
      ¬ IsOfFinOrder q := by
  refine ⟨fun h hq ↦ ?_, fun h _ ↦ eq_top_of_rescale h⟩
  obtain ⟨n, hn, he⟩ := hq.exists_pow_eq_one
  obtain ⟨hb, ht, hm⟩ := span_T_sub_one_of_period (q := q) (n := n) (by omega)
    (by simpa only [zpow_natCast] using he)
  exact ht (h _ hm hb)

end Ideal
