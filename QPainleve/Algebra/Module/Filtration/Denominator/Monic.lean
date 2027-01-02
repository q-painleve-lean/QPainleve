/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Annihilator
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Denominator.Basic

/-! # Clearing simultaneous filtration bounds by a monic polynomial -/

public section

open Polynomial Submodule

namespace Module.End

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    {D : End R M} {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i))

include ha

/-- A common monic denominator for a finite collection of intervals.
Only the crossed grades need to be finite. No eigenvalues need to be
chosen, and the intervals may have overlapping spectra. -/
theorem exists_monic_le_comap_aeval_intersectionStep (l r : ι → ℤ)
    (hl : ∀ i, P i (l i) ≤ (P i (l i)).comap D) (hr : ∀ i, P i (r i) ≤ (P i (r i)).comap D)
    (hf : ∀ i n, l i ≤ n → n < r i → Module.Finite R ((P i n).Subquotient (P i (n + 1)))) :
    ∃ p : R[X], p.Monic ∧ intersectionStep P l ≤ (intersectionStep P r).comap (aeval D p) := by
  let := Fintype.ofFinite ι
  have he (i) : ∃ p : R[X], p.Monic ∧ P i (l i) ≤ (P i (r i)).comap (aeval D p) := by
    rcases le_total (l i) (r i) with h | h
    · have := finite_filtrationInterval (F := P i) (fun _ _ _ ↦ ha i (by omega)) h (hf i)
      exact Subquotient.exists_monic_le_comap_aeval (hl i) (hr i)
    · refine ⟨1, monic_one, fun x hx ↦ ?_⟩
      rw [mem_comap, map_one, one_apply_eq_self]
      exact ha i h hx
  choose p hp h using he
  refine ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ ↦ hp i), fun x hx ↦ ?_⟩
  rw [mem_comap, intersectionStep_def]
  rw [intersectionStep_def] at hx
  exact aeval_mem_iInf_of_dvd (V := fun i ↦ P i (r i)) (q := p)
    (fun i ↦ (mem_endPreserving R).mpr fun _ hy ↦ hr i hy)
    h (fun i ↦ Finset.dvd_prod_of_mem p (Finset.mem_univ i)) hx

/-- Every vector can be brought into any simultaneous cut by a monic
polynomial, provided all rows are exhaustive and the grades below the cut
are finite. -/
theorem exists_monic_aeval_mem_intersectionStep (r : ι → ℤ)
    (hd : ∀ i n, n ≤ r i → P i n ≤ (P i n).comap D)
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hf : ∀ i n, n < r i → Module.Finite R ((P i n).Subquotient (P i (n + 1))))
    (x : M) : ∃ p : R[X], p.Monic ∧ aeval D p x ∈ intersectionStep P r := by
  obtain ⟨l, hl⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  obtain ⟨p, hp, h⟩ := exists_monic_le_comap_aeval_intersectionStep ha (l ⊓ r) r
    (fun i ↦ hd i _ (min_le_right _ _)) (fun i ↦ hd i _ le_rfl)
    (fun i n _ hn ↦ hf i n hn)
  exact ⟨p, hp, h (antitone_intersectionStep P ha inf_le_left hl)⟩

end Module.End
