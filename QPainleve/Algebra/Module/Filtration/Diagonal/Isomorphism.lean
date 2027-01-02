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
arbitrary sections. In the reverse direction, simultaneous lifting on
the target one step further gives surjectivity on the grades at the cut.
-/

public section

open Submodule Function

/-- A simultaneous lift at a refinement gives representatives in the
original cut for every class in the interval on a single row. -/
theorem Submodule.intersectionStep_sup_eq_of_surjective_filtrationDiagonal
    {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {c d : ι → ℤ}
    (ha : ∀ i, P i (d i) ≤ P i (c i)) (hl : Surjective (filtrationDiagonal P d))
    (i : ι) : intersectionStep P c ⊔ P i (d i) = P i (c i) := by
  rw [filtrationDiagonal_def] at hl
  have he := Subquotient.independentLifts_of_surjective_pi_mkQ
    (fun j ↦ P j (c j)) (fun j ↦ P j (d j)) ha hl
  refine le_antisymm (sup_le (intersectionStep_le P i) (ha i)) ?_
  rw [intersectionStep_def]
  exact ((Subquotient.independentLifts_iff _ _).mp he i).trans (sup_le_sup_right inf_le_left _)

namespace LinearMap

variable {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    (f : M →ₗ[R] N) (h : ∀ i n, P i n ≤ (Q i n).comap f)
    {c : ι → ℤ}

include h

/-- A surjection on simultaneous sections induces surjections on all
grades at that cut if the target admits independent lifts one step further. -/
theorem surjective_grades_of_surjOn_intersectionStep
    (ha : ∀ i, Q i (c i + 1) ≤ Q i (c i))
    (hl : Surjective (filtrationDiagonal Q (c + 1)))
    (hs : Set.SurjOn f (intersectionStep P c) (intersectionStep Q c)) (i : ι) :
    Surjective (Subquotient.map f (h i (c i)) (h i (c i + 1))) := by
  rw [Subquotient.map_surjective_iff]
  have he := intersectionStep_sup_eq_of_surjective_filtrationDiagonal (c := c) ha hl i
  refine he.ge.trans (sup_le_sup ?_ le_rfl)
  exact Set.Subset.trans hs (Set.image_mono (intersectionStep_le P i))

/-- Reflection of the tighter cut on simultaneous sections gives
injectivity on the individual grades whenever the source has independent
lifts there. No lifting hypothesis on the target is needed. -/
theorem injective_grades_of_inf_comap_intersectionStep_le
    (ha : ∀ i, P i (c i + 1) ≤ P i (c i))
    (hl : Surjective (filtrationDiagonal P (c + 1)))
    (hs : intersectionStep P c ⊓ (intersectionStep Q (c + 1)).comap f ≤
      intersectionStep P (c + 1)) (i : ι) :
    Injective (Subquotient.map f (h i (c i)) (h i (c i + 1))) := by
  let A (j : ι) := P j (c j) ⊓ (Q j (c j + 1)).comap f
  let B (j : ι) := P j (c j + 1)
  rw [Subquotient.map_injective_iff]
  suffices hh : A ≤ B from hh i
  rw [filtrationDiagonal_def] at hl
  refine (iInf_le_iInf_iff_of_surjective_pi_mkQ B hl
    (show B ≤ A from fun j ↦ le_inf (ha j) (h j _)) le_rfl).mp ?_
  rw [intersectionStep_def P c, intersectionStep_def Q, intersectionStep_def P,
    comap_iInf, ← iInf_inf_eq] at hs
  exact hs

/-- Surjectivity on the lower grades lets us lift modulo each row.
A simultaneous lift on the source then leaves just the given cut. -/
theorem surjective_of_surjOn_intersectionStep
    (ha : ∀ i, Antitone (Q i)) (hex : ∀ i, ⨆ n, Q i n = ⊤)
    (hl : Surjective (filtrationDiagonal P c))
    (hg : ∀ i, ∀ n < c i, Surjective (Subquotient.map f (h i n) (h i (n + 1))))
    (hs : Set.SurjOn f (intersectionStep P c) (intersectionStep Q c)) :
    Surjective f := by
  intro y
  have he (i : ι) : ∃ x, y - f x ∈ Q i (c i) := by
    have hy : y ∈ range f ⊔ Q i (c i) := by
      rw [f.range_sup_eq_top_of_surjective_grades (ha i) (hex i) (h i) (hg i)]
      exact mem_top
    obtain ⟨_, ⟨x, rfl⟩, z, hz, rfl⟩ := mem_sup.mp hy
    exact ⟨x, by simpa using hz⟩
  choose x hx using he
  rw [filtrationDiagonal_def] at hl
  obtain ⟨z, hz⟩ := (surjective_pi_mkQ_iff_exists_sub_mem _).mp hl x
  have hy : y - f z ∈ intersectionStep Q c := by
    refine (mem_intersectionStep _).mpr fun i ↦ ?_
    have ht : f (x i - z) ∈ Q i (c i) := h i _ (hz i)
    simpa only [map_sub, sub_add_sub_cancel] using (Q i _).add_mem (hx i) ht
  obtain ⟨w, _, hw⟩ := hs hy
  exact ⟨w + z, by rw [map_add, hw, sub_add_cancel]⟩

/-- A bijection on a single cut and on every grade is strict and
bijective globally. Neither individual nor joint separation is required. -/
theorem bijective_and_map_eq_of_bijOn_intersectionStep
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hb : ∀ i, Antitone (Q i)) (hey : ∀ i, ⨆ n, Q i n = ⊤)
    (hl : Surjective (filtrationDiagonal P c))
    (hg : ∀ i n, Bijective (Subquotient.map f (h i n) (h i (n + 1))))
    (hs : Set.BijOn f (intersectionStep P c) (intersectionStep Q c)) :
    Bijective f ∧ ∀ i n, (P i n).map f = Q i n := by
  have he (i : ι) (n : ℤ) : (Q i n).comap f = P i n := by
    refine le_antisymm (fun x hx ↦ ?_) (h i n)
    exact f.mem_of_injective_grades (ha i) (hex i) (h i) (fun j _ ↦ (hg i j).1)
      fun _ hj ↦ hb i hj hx
  have hu := f.surjective_of_surjOn_intersectionStep h hb hey hl
    (fun i n _ ↦ (hg i n).2) hs.surjOn
  refine ⟨⟨?_, hu⟩, fun i n ↦ ?_⟩
  · rw [← ker_eq_bot]
    refine eq_bot_iff.mpr fun x hx ↦ hs.injOn ?_ (zero_mem _) ?_
    · refine (mem_intersectionStep _).mpr fun i ↦ ?_
      rw [← he, mem_comap, mem_ker.mp hx]
      exact zero_mem _
    · rw [mem_ker.mp hx, map_zero]
  · rw [← he, map_comap_eq_of_surjective hu]

end LinearMap
