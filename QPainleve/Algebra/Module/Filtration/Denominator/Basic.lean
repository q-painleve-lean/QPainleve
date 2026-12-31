/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.End.Preserving
import QPainleve.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Clearing denominators on a family of filtrations

When an operator acts by scalars on successive quotients, a polynomial
in the operator moves a section up through the corresponding steps.
-/

public section

open Polynomial

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {D : Module.End R M} {P Q : Submodule R M} {c : R}

/-- A scalar action on a subquotient determines the action of every polynomial. -/
theorem aeval_sub_eval_smul_mem (hle : Q ≤ P)
    (h : ∀ x ∈ P, D x - c • x ∈ Q) (p : R[X]) {x : M} (hx : x ∈ P) :
    aeval D p x - p.eval c • x ∈ Q := by
  have hd : D ∈ P.endPreserving R := (Submodule.mem_endPreserving R).mpr
    fun _ hx ↦ D.le_comap_of_scalar hle c h hx
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := c)
  have he := h _ ((Submodule.mem_endPreserving R).mp
    (Submodule.aeval_mem_endPreserving R hd r) x hx)
  have heq := DFunLike.congr_fun (congrArg (aeval D) hr) x
  simp only [map_sub, map_mul, aeval_X, aeval_C, LinearMap.sub_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply] at heq
  exact heq.symm ▸ he

variable {ι : Type*} {N : Type*} [AddCommGroup N] [Module R N]
  {U V : ι → Submodule R M} {e : ι → R} {s : Finset ι}
  {H : Submodule R N} {T : N →ₗ[R] M}

/-- A common multiple of polynomials that map each source into its invariant
target maps the intersection of the sources into the intersection of the targets. -/
theorem aeval_mem_iInf_of_dvd (hd : ∀ i, D ∈ (V i).endPreserving R)
    {q : ι → R[X]} (hq : ∀ i, U i ≤ (V i).comap (aeval D (q i)))
    {p : R[X]} (hp : ∀ i, q i ∣ p) {x : M} (hx : x ∈ ⨅ i, U i) :
    aeval D p x ∈ ⨅ i, V i := by
  refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
  obtain ⟨b, rfl⟩ := hp i
  rw [mul_comm, map_mul, mul_apply_eq_comp]
  exact (Submodule.mem_endPreserving R).mp (Submodule.aeval_mem_endPreserving R (hd i) b)
    _ (hq i ((Submodule.mem_iInf _).mp hx i))

/-- A polynomial that vanishes at the eigenvalues of the active quotients
clears all the corresponding poles simultaneously. -/
theorem mapsTo_aeval_of_eval_eq_zero (hle : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∉ s, D ∈ (V i).endPreserving R)
    (hc : ∀ i ∈ s, ∀ x ∈ U i, D x - e i • x ∈ V i)
    (hu : ∀ i ∈ s, Set.MapsTo T H (U i))
    (hv : ∀ i ∉ s, Set.MapsTo T H (V i))
    {p : R[X]} (hp : ∀ i ∈ s, p.eval (e i) = 0) :
    Set.MapsTo (aeval D p ∘ₗ T) H (⨅ i, V i : Submodule R M) := by
  intro x hx
  refine (Submodule.mem_iInf _).mpr fun i ↦ ?_
  by_cases hi : i ∈ s
  · simpa only [hp i hi, zero_smul, sub_zero, LinearMap.comp_apply] using
      aeval_sub_eval_smul_mem (hle i hi) (hc i hi) p (hu i hi hx)
  · exact (Submodule.mem_endPreserving R).mp
      (Submodule.aeval_mem_endPreserving R (hd i hi) p) _ (hv i hi hx)

/-- If every active quotient detects scalars on the image and the eigenvalue
differences are regular, the product of linear factors is the least denominator
for divisibility. This does not require the coefficient ring to be reduced. -/
theorem mapsTo_aeval_iff_prod_dvd (hle : ∀ i ∈ s, V i ≤ U i)
    (hd : ∀ i ∉ s, D ∈ (V i).endPreserving R)
    (hc : ∀ i ∈ s, ∀ x ∈ U i, D x - e i • x ∈ V i)
    (hu : ∀ i ∈ s, Set.MapsTo T H (U i))
    (hv : ∀ i ∉ s, Set.MapsTo T H (V i))
    (hs : ∀ i ∈ s, ∀ r : R, (∀ x ∈ H, r • T x ∈ V i) → r = 0)
    (he : (s : Set ι).Pairwise fun i j ↦ IsRegular (e i - e j)) (p : R[X]) :
    Set.MapsTo (aeval D p ∘ₗ T) H (⨅ i, V i : Submodule R M) ↔
      (∏ i ∈ s, (X - C (e i))) ∣ p := by
  constructor
  · intro hm
    apply prod_X_sub_C_dvd_of_regular he
    intro i hi
    apply hs i hi
    intro x hx
    have h : aeval D p (T x) ∈ V i := (Submodule.mem_iInf _).mp (hm hx) i
    simpa using (V i).sub_mem h (aeval_sub_eval_smul_mem (hle i hi) (hc i hi) p (hu i hi hx))
  · intro hp
    apply mapsTo_aeval_of_eval_eq_zero hle hd hc hu hv
    exact fun i hi ↦ dvd_iff_isRoot.mp ((Finset.dvd_prod_of_mem _ hi).trans hp)

end Module.End

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Relax exactly the specified set of lower bounds by n steps. -/
private noncomputable def relaxed (P : ι → ℤ → Submodule R M) (s : Finset ι) (n : ℕ) (i : ι) :
    Submodule R M := by
  classical
  exact P i (if i ∈ s then -(n : ℤ) else 0)

variable {P : ι → ℤ → Submodule R M} {s : Finset ι} {D T : Module.End R M}
  {e : ι → ℕ → R}

@[simp] private theorem relaxed_zero (P : ι → ℤ → Submodule R M) (s : Finset ι) (i : ι) :
    relaxed P s 0 i = P i 0 := by simp [relaxed]

/-- Iteration of a shift can introduce poles only where the shift is negative. -/
private theorem iterate_mem_relaxed (ht : ∀ i ∈ s, ∀ k : ℤ, ∀ x ∈ P i k, T x ∈ P i (k - 1))
    (ht' : ∀ i ∉ s, ∀ x ∈ P i 0, T x ∈ P i 0) {x : M}
    (hx : x ∈ ⨅ i, P i 0) (n : ℕ) :
    (T ^ n) x ∈ ⨅ i, relaxed P s n i := by
  have he (n : ℕ) : (⨅ i, relaxed P s n i).map T ≤ ⨅ i, relaxed P s (n + 1) i := by
    rintro _ ⟨y, ih, rfl⟩
    apply (Submodule.mem_iInf _).mpr
    intro i
    have h := (Submodule.mem_iInf _).mp ih i
    by_cases hi : i ∈ s
    · simp [relaxed, hi] at h ⊢
      simpa only [sub_eq_add_neg, add_comm] using ht i hi _ _ h
    · simp only [relaxed, ite_eq_right hi] at h ⊢
      exact ht' i hi _ h
  simpa only [zero_add] using Module.End.pow_apply_mem_of_map_le
    (F := fun m ↦ ⨅ i, relaxed P s m i) he (m := 0) (y := x) (by simpa using hx) n

/-- Clear all negative degrees in a finite collection of filtrations.
The factors are indexed by depth, starting with the degree -1 quotient. -/
private theorem clear_relaxed (ha : ∀ i, Antitone (P i))
    (hd : ∀ i ∉ s, D ∈ (P i 0).endPreserving R)
    (hc : ∀ i ∈ s, ∀ k : ℕ, ∀ x ∈ P i (-(k : ℤ) - 1), D x - e i k • x ∈ P i (-k))
    (n : ℕ) {x : M} (hx : x ∈ ⨅ i, relaxed P s n i) :
    aeval D (∏ k ∈ Finset.range n, ∏ i ∈ s, (X - C (e i k))) x ∈ ⨅ i, P i 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, mul_apply_eq_comp]
    apply ih
    have hl (i) : relaxed P s n i ≤ relaxed P s (n + 1) i := by
      unfold relaxed
      apply ha i
      split <;> omega
    refine Module.End.mapsTo_aeval_of_eval_eq_zero (s := s) (e := fun i ↦ e i n)
      (T := LinearMap.id)
      (H := ⨅ i, relaxed P s (n + 1) i) (fun i _ ↦ hl i) ?_ ?_ ?_ ?_ ?_ hx
    · intro i hi
      simpa [relaxed, hi] using hd i hi
    · intro i hi
      simpa [relaxed, hi, sub_eq_add_neg, add_comm] using hc i hi n
    · intro i _ y hy
      exact (Submodule.mem_iInf _).mp hy i
    · intro i hi y hy
      simpa [relaxed, hi] using (Submodule.mem_iInf _).mp hy i
    · exact fun i hi ↦ dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ hi)

/-- Clear all poles of an iterate when every shift is at least minus one.
Only the labels of shift minus one contribute factors. -/
theorem clear_shift [Fintype ι] {a : ι → ℤ} {e : ι → ℤ → R}
    (ha : ∀ i, Antitone (P i)) (hs : ∀ i, -1 ≤ a i)
    (ht : ∀ i k, ∀ x ∈ P i k, T x ∈ P i (k + a i))
    (hc : ∀ i k, ∀ x ∈ P i k, D x - e i k • x ∈ P i (k + 1))
    (n : ℕ) {x : M} (hx : x ∈ ⨅ i, P i 0) :
    aeval D (∏ k ∈ Finset.range n, ∏ i with a i = -1,
      (X - C (e i (-(k : ℤ) - 1)))) ((T ^ n) x) ∈ ⨅ i, P i 0 := by
  refine clear_relaxed (s := Finset.univ.filter fun i ↦ a i = -1)
    (e := fun i k ↦ e i (-(k : ℤ) - 1))
    ha (fun i _ ↦ (Submodule.mem_endPreserving R).mpr fun _ hy ↦
      D.le_comap_of_scalar (ha i (by decide : (0 : ℤ) ≤ 0 + 1)) _ (hc i 0) hy)
    ?_ n (iterate_mem_relaxed ?_ ?_ hx n)
  · intro i _ k
    simpa using hc i (-(k : ℤ) - 1)
  · intro i hi k y hy
    have hi' := (Finset.mem_filter.mp hi).2
    simpa [hi', sub_eq_add_neg] using ht i k y hy
  · intro i hi y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ha i (by have := hs i; omega : 0 ≤ 0 + a i) (ht i 0 y hy)

end Module.End
