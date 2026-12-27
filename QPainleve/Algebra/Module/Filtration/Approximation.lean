/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving
public import Mathlib.Data.Int.Interval
import TauCeti.LinearAlgebra.Submodule.Filtration
import QPainleve.Algebra.Module.Filtration.Intersection
import Mathlib.Order.SuccPred.Int
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Approximation for filtrations with disjoint spectra

For two choices of lower bounds, only the eigenvalues on opposite sides
of the comparison need to be separated. A Bézout identity then gives
a polynomial in the common operator which separates the two sets of
conditions, uniformly in the vector being approximated.
-/

public section

open Polynomial

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D : Module.End R M} {F : ℤ → Submodule R M} {c : ℤ → R}

/-- The product of successive linear factors takes the lower step to the
upper step. Repetitions within an interval are allowed. -/
theorem aeval_prod_Ico_mem {l r : ℤ} (hl : l ≤ r)
    (hc : ∀ n ∈ Set.Ico l r, ∀ x ∈ F n, D x - c n • x ∈ F (n + 1))
    {x : M} (hx : x ∈ F l) :
    aeval D (∏ n ∈ Finset.Ico l r, (X - C (c n))) x ∈ F r := by
  induction r using Int.inductionOn' (b := l) with
  | zero => simpa using hx
  | succ k hk ih =>
    rw [← Finset.prod_Ico_mul_eq_prod_Ico_add_one hk, mul_comm, map_mul, mul_apply_eq_comp,
      map_sub, aeval_X, aeval_C]
    exact hc k ⟨hk, by omega⟩ _ (ih hk fun n hn ↦ hc n ⟨hn.1, by have := hn.2; omega⟩)
  | pred k hk => omega

variable {P : ι → ℤ → Submodule R M} {e : ι → ℤ → R} {l r : ι → ℤ}

/-- A common multiple of the interval products raises all bounds at once. -/
theorem aeval_mem_iInf_of_prod_dvd (hl : l ≤ r)
    (hd : ∀ i, D ∈ (P i (r i)).endPreserving R)
    (hc : ∀ i, ∀ n ∈ Set.Ico (l i) (r i), ∀ x ∈ P i n, D x - e i n • x ∈ P i (n + 1))
    {p : R[X]} (hp : ∀ i, (∏ n ∈ Finset.Ico (l i) (r i), (X - C (e i n))) ∣ p)
    {x : M} (hx : x ∈ ⨅ i, P i (l i)) :
    aeval D p x ∈ ⨅ i, P i (r i) := by
  refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
  obtain ⟨q, rfl⟩ := hp i
  rw [mul_comm, map_mul, mul_apply_eq_comp]
  exact (Submodule.mem_endPreserving R).mp (Submodule.aeval_mem_endPreserving R (hd i) q)
    _ (aeval_prod_Ico_mem (hl i) (hc i) ((Submodule.mem_iInf _).mp hx i))

variable (ha : ∀ i, Antitone (P i))
  (hc : ∀ i n, ∀ x ∈ P i n, D x - e i n • x ∈ P i (n + 1))

include ha hc

/-- Two sets of bounds can be separated by one polynomial in D whenever
the intervening eigenvalues on opposite sides have unit differences.
No global separation, finite generation or exhaustivity is required. -/
theorem exists_aeval_separating_bounds [Finite ι] (l r : ι → ℤ)
    (hs : ∀ i j, ∀ m ∈ Set.Ico (r i) (l i), ∀ n ∈ Set.Ico (l j) (r j),
      IsUnit (e i m - e j n)) :
    ∃ p : R[X], ∀ x ∈ ⨅ i, P i ((l ⊓ r) i),
      aeval D p x ∈ ⨅ i, P i (l i) ∧ x - aeval D p x ∈ ⨅ i, P i (r i) := by
  classical
  let _ := Fintype.ofFinite ι
  let Q (a : ι → ℤ) := ∏ i, ∏ n ∈ Finset.Ico ((l ⊓ r) i) (a i), (X - C (e i n))
  have hcop : IsCoprime (Q l) (Q r) := by
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦
      IsCoprime.prod_left fun m hm ↦ IsCoprime.prod_right fun n hn ↦ ?_
    simp only [Finset.mem_Ico, Pi.inf_apply] at hm hn
    exact isCoprime_X_sub_C_of_isUnit_sub
      (hs i j m ⟨by omega, hm.2⟩ n ⟨by omega, hn.2⟩)
  obtain ⟨u, v, huv⟩ := hcop
  have hmem (a : ι → ℤ) (hle : l ⊓ r ≤ a) (b : R[X]) {x : M}
      (hx : x ∈ ⨅ i, P i ((l ⊓ r) i)) : aeval D (b * Q a) x ∈ ⨅ i, P i (a i) := by
    refine aeval_mem_iInf_of_prod_dvd hle ?_ (fun i n _ ↦ hc i n) ?_ hx
    · intro i
      exact (Submodule.mem_endPreserving R).mpr fun _ hy ↦
        D.le_comap_of_scalar (ha i (by omega : a i ≤ a i + 1)) _ (hc i (a i)) hy
    · exact fun i ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨u * Q l, fun x hx ↦ ⟨hmem l inf_le_left u hx, ?_⟩⟩
  have he := DFunLike.congr_fun (congrArg (aeval D) huv) x
  rw [map_add, map_one, LinearMap.add_apply, one_apply_eq_self] at he
  rw [sub_eq_of_eq_add' he.symm]
  exact hmem r inf_le_right v hx

/-- For disjoint spectra on opposite sides, componentwise minima give sums of modules. -/
theorem sup_iInf_eq_iInf_min [Finite ι] (l r : ι → ℤ)
    (hs : ∀ i j, ∀ m ∈ Set.Ico (r i) (l i), ∀ n ∈ Set.Ico (l j) (r j),
      IsUnit (e i m - e j n)) :
    (⨅ i, P i (l i)) ⊔ (⨅ i, P i (r i)) = ⨅ i, P i (min (l i) (r i)) := by
  refine le_antisymm (sup_le (iInf_mono fun i ↦ ha i (min_le_left _ _))
    (iInf_mono fun i ↦ ha i (min_le_right _ _))) ?_
  obtain ⟨p, hp⟩ := exists_aeval_separating_bounds ha hc l r hs
  intro x hx
  obtain ⟨hy, hz⟩ := hp x hx
  exact Submodule.mem_sup.mpr ⟨_, hy, _, hz, add_sub_cancel _ _⟩

/-- Correct one component of a vector with a known lower bound there. Only
the grades crossed at that component need to separate from the other labels. -/
theorem exists_single_approximation_of_mem [Finite ι]
    {b : ι → ℤ} (i : ι) (r : ι → ℤ) {t : ℤ} {x : M}
    (ht : x ∈ P i t) (hb : ∀ j, j ≠ i → x ∈ P j (b j))
    (hs : ∀ j, j ≠ i → ∀ m ∈ Set.Ico (b j) (r j), ∀ n ∈ Set.Ico t (r i), IsUnit (e j m - e i n)) :
    ∃ y, x - y ∈ P i (r i) ∧ ∀ j, j ≠ i → y ∈ P j (r j) := by
  classical
  let low (j : ι) := min (b j) (r j)
  let l (j : ι) := if j = i then t else r j
  let u (j : ι) := if j = i then r j else low j
  have hx : x ∈ (⨅ j, P j (l j)) ⊔ ⨅ j, P j (u j) := by
    rw [sup_iInf_eq_iInf_min ha hc l u (by
      intro j k m hm n hn
      simp only [Set.mem_Ico, l, u, low] at hm hn
      have hk : k = i := by by_contra h; simp [h] at hn; omega
      subst k
      have hj : j ≠ i := by intro h; simp [h] at hm; omega
      simp only [ite_eq_right hj] at hm
      exact hs j hj m ⟨by omega, hm.2⟩ n (by simpa using hn))]
    refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simp only [l, u, ite_true]
      exact ha i (min_le_left _ _) ht
    · refine ha j ?_ (hb j hj)
      simp [l, u, low, hj]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨y, ?_, fun j hj ↦ ?_⟩
  · simpa [u] using (Submodule.mem_iInf _).mp hz i
  · simpa [l, hj] using (Submodule.mem_iInf _).mp hy j

/-- For an exhaustive family one can correct a single prescribed value
without affecting any other label modulo its specified step. -/
theorem exists_single_approximation [Finite ι]
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (i : ι) (hs : ∀ j, j ≠ i → ∀ m n, IsUnit (e j m - e i n))
    (r : ι → ℤ) (x : M) :
    ∃ y, x - y ∈ P i (r i) ∧ ∀ j, j ≠ i → y ∈ P j (r j) := by
  obtain ⟨b, hb⟩ := Submodule.exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  exact exists_single_approximation_of_mem ha hc (b := b) i r
    (Submodule.intersectionStep_le P i hb) (fun j _ ↦ Submodule.intersectionStep_le P j hb)
    (fun j hj m _ n _ ↦ hs j hj m n)

/-- Weak approximation to arbitrary precision at every label at once. -/
theorem exists_simultaneous_approximation [Finite ι]
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i j, i ≠ j → ∀ m n, IsUnit (e i m - e j n))
    (r : ι → ℤ) (x : ι → M) :
    ∃ y, ∀ i, x i - y ∈ P i (r i) := by
  classical
  let _ := Fintype.ofFinite ι
  choose z hz ho using fun i ↦ exists_single_approximation ha hc hex i (fun j ↦ hs j i) r (x i)
  refine ⟨∑ i, z i, fun i ↦ ?_⟩
  rw [← Finset.add_sum_erase _ z (Finset.mem_univ i), ← sub_sub]
  exact (P i (r i)).sub_mem (hz i) ((P i (r i)).sum_mem fun j hj ↦
    ho j i (Finset.mem_erase.mp hj).1.symm)

/-- Comparing two intersections detects the individual step inclusions
even when some graded quotients vanish. -/
theorem iInf_le_iInf_iff_of_separated_spectra [Finite ι]
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : ∀ i j, i ≠ j → ∀ m n, IsUnit (e i m - e j n))
    (l r : ι → ℤ) :
    (⨅ i, P i (l i)) ≤ (⨅ i, P i (r i)) ↔ ∀ i, P i (l i) ≤ P i (r i) := by
  refine ⟨fun h i x hx ↦ ?_, iInf_mono⟩
  obtain ⟨y, hy, ho⟩ := exists_single_approximation ha hc hex i (fun j ↦ hs j i) (l ⊔ r) x
  have hm : y ∈ ⨅ j, P j (l j) := by
    refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst j
      simpa using (P i (l i)).sub_mem hx (ha i (show l i ≤ (l ⊔ r) i from le_sup_left) hy)
    · exact ha j (show l j ≤ (l ⊔ r) j from le_sup_left) (ho j hj)
  simpa using (P i (r i)).add_mem (ha i (show r i ≤ (l ⊔ r) i from le_sup_right) hy)
    ((Submodule.mem_iInf _).mp (h hm) i)

end Module.End

namespace Submodule

/-- Separation of all grades for negative and positive degrees implies separation
on the finite intervals traversed in opposite directions between two translates.
In particular, labels of degree zero impose no condition. -/
theorem isUnit_sub_of_opposite_translates {ι R : Type*} [Ring R] {a : ι → ℤ} {e : ι → ℤ → R}
    (hs : ∀ i j, a i < 0 → 0 < a j → ∀ m n, IsUnit (e i m - e j n))
    (l : ι → ℤ) {r s : ℤ} (hrs : r ≤ s) :
    ∀ i j, ∀ m ∈ Set.Ico ((l + s • a) i) ((l + r • a) i),
      ∀ n ∈ Set.Ico ((l + r • a) j) ((l + s • a) j), IsUnit (e i m - e j n) := by
  intro i j m hm n hn
  simp only [Set.mem_Ico, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm hn
  refine hs i j ?_ ?_ m n
  · by_contra! hi
    have := mul_le_mul_of_nonneg_right hrs hi
    omega
  · by_contra! hj
    have := mul_le_mul_of_nonpos_right hrs hj
    omega

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

/-- The sum with a translate only needs separation between eigenvalues on the
two finite intervals crossed in opposite directions by the shift. -/
theorem sup_map_iInf_shift_of_separated [Finite ι] (ha : ∀ i, Antitone (P i))
    {D : Module.End R M} {e : ι → ℤ → R}
    (hc : ∀ i k, ∀ x ∈ P i k, D x - e i k • x ∈ P i (k + 1))
    (l : ι → ℤ)
    (hs : ∀ i j, ∀ m ∈ Set.Ico (l i + a i) (l i), ∀ n ∈ Set.Ico (l j) (l j + a j),
      IsUnit (e i m - e j n)) :
    (⨅ i, P i (l i)) ⊔ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + min 0 (a i)) := by
  rw [← intersectionStep_def, map_intersectionStep hf, intersectionStep_def,
    intersectionStep_def, Module.End.sup_iInf_eq_iInf_min ha hc l (l + a) hs]
  simp [add_min]

end Submodule
