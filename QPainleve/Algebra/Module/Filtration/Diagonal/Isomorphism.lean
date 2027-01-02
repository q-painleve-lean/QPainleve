/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Grade.Injective
import QPainleve.Algebra.Module.Filtration.Grade.Surjective
import QPainleve.LinearAlgebra.Quotient.Diagonal.Basic

/-!
# Detecting filtered isomorphisms on one simultaneous cut

Surjectivity at the cut and on the grades below it suffices to lift
arbitrary sections. Combined with injectivity on all grades, a bijection
on one cut gives a global filtered isomorphism.
-/

public section

open Submodule Function

namespace LinearMap

variable {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    (f : M →ₗ[R] N)

variable (h : ∀ i n, P i n ≤ (Q i n).comap f) {c : ι → ℤ}

include h

/-- Surjectivity on the lower grades lets us lift modulo each row.
A simultaneous lift on the source then leaves just the given cut. -/
theorem surjective_of_intersectionStep_le_range
    (ha : ∀ i, Antitone (Q i)) (hex : ∀ i, range f ⊔ ⨆ n, Q i n = ⊤)
    (hl : Surjective (filtrationDiagonal P c))
    (hg : ∀ i, ∀ n < c i, Surjective (Subquotient.map f (h i n) (h i (n + 1))))
    (hs : intersectionStep Q c ≤ range f) :
    Surjective f := by
  rw [filtrationDiagonal_def] at hl
  rw [intersectionStep_def] at hs
  exact f.surjective_of_iInf_le_range hl (fun i ↦ h i (c i))
    (fun i ↦ (f.range_sup_eq_range_sup_iSup_of_surjective_grades (ha i) (h i) (hg i)).trans
      (hex i)) hs

/-- A bijection on a single cut, injectivity on every grade, and surjectivity
on the grades below the cut are strict and bijective globally. Neither
individual nor joint separation is required. -/
theorem bijective_and_map_eq_of_bijOn_intersectionStep
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hb : ∀ i, Antitone (Q i)) (hey : ∀ i, range f ⊔ ⨆ n, Q i n = ⊤)
    (hl : Surjective (filtrationDiagonal P c))
    (hi : ∀ i n, Injective (Subquotient.map f (h i n) (h i (n + 1))))
    (hgs : ∀ i, ∀ n < c i, Surjective (Subquotient.map f (h i n) (h i (n + 1))))
    (hs : Set.BijOn f (intersectionStep P c) (intersectionStep Q c)) :
    Bijective f ∧ ∀ i n, (P i n).map f = Q i n := by
  have he (i : ι) (n : ℤ) : (Q i n).comap f = P i n := by
    refine le_antisymm (fun x hx ↦ ?_) (h i n)
    obtain ⟨m, hm⟩ := (mem_iSup_of_directed _ (ha i).directed_le (x := x)).mp
      (by rw [hex i]; exact mem_top)
    exact f.mem_of_injective_grades (ha i) (h i) (fun j _ _ ↦ hi i j) hm
      fun _ _ hj ↦ hb i hj hx
  have hu := f.surjective_of_intersectionStep_le_range h hb hey hl hgs
    (Set.Subset.trans hs.surjOn (Set.image_subset_range ..))
  refine ⟨⟨?_, hu⟩, fun i n ↦ ?_⟩
  · rw [← ker_eq_bot]
    refine eq_bot_iff.mpr fun x hx ↦ hs.injOn ?_ (zero_mem _) ?_
    · refine (mem_intersectionStep _).mpr fun i ↦ ?_
      rw [← he, mem_comap, mem_ker.mp hx]
      exact zero_mem _
    · rw [mem_ker.mp hx, map_zero]
  · rw [← he, map_comap_eq_of_surjective hu]

end LinearMap
