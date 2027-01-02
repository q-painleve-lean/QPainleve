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
arbitrary sections. In the reverse direction, independent lifts on
the target give surjectivity on the grades at the cut.
-/

public section

open Submodule Function

namespace LinearMap

variable {ι R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule R N}
    (f : M →ₗ[R] N)

/-- A surjection on simultaneous sections induces surjections on the
interval at that cut if the target admits independent lifts there. -/
theorem surjective_grades_of_surjOn_intersectionStep
    {c d : ι → ℤ}
    (hl : Subquotient.IndependentLifts (fun j ↦ Q j (c j)) (fun j ↦ Q j (d j)))
    (hs : Set.SurjOn f (intersectionStep P c) (intersectionStep Q c))
    {i : ι} (hc : P i (c i) ≤ (Q i (c i)).comap f) (hd : P i (d i) ≤ (Q i (d i)).comap f) :
    Surjective (Subquotient.map f hc hd) := by
  rw [Subquotient.map_surjective_iff]
  refine (((Subquotient.independentLifts_iff _ _).mp hl i).trans
    (sup_le_sup_right inf_le_left _)).trans (sup_le_sup ?_ le_rfl)
  rw [← intersectionStep_def]
  exact Set.Subset.trans hs (Set.image_mono (intersectionStep_le P i))

/-- Reflection of a refined cut on simultaneous sections gives
injectivity on the individual intervals whenever the source has independent
lifts there. No lifting hypothesis on the target is needed. -/
theorem injective_grades_of_inf_comap_intersectionStep_le
    {c d : ι → ℤ}
    (hd : ∀ j, P j (d j) ≤ (Q j (d j)).comap f)
    (hl : Subquotient.IndependentLifts (fun j ↦ P j (c j)) (fun j ↦ P j (d j)))
    (hs : intersectionStep P c ⊓ (intersectionStep Q d).comap f ≤ intersectionStep P d)
    {i : ι} (hc : P i (c i) ≤ (Q i (c i)).comap f) :
    Injective (Subquotient.map f hc (hd i)) := by
  rw [Subquotient.map_injective_iff]
  rintro x ⟨hxc, hfx⟩
  obtain ⟨y, ⟨hyc, hyd⟩, z, hz, rfl⟩ :=
    mem_sup.mp (((Subquotient.independentLifts_iff _ _).mp hl i) hxc)
  rw [← intersectionStep_def] at hyc
  have hyQ : y ∈ (intersectionStep Q d).comap f := by
    rw [mem_comap, mem_intersectionStep]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa only [map_add, add_sub_cancel_right] using (Q j (d j)).sub_mem hfx (hd j hz)
    · exact hd j ((mem_iInf _).mp ((mem_iInf _).mp hyd j) hj)
  exact (P i (d i)).add_mem (intersectionStep_le P i (hs ⟨hyc, hyQ⟩)) hz

variable (h : ∀ i n, P i n ≤ (Q i n).comap f) {c : ι → ℤ}

include h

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

/-- A bijection on a single cut, injectivity on every grade, and surjectivity
on the grades below the cut are strict and bijective globally. Neither
individual nor joint separation is required. -/
theorem bijective_and_map_eq_of_bijOn_intersectionStep
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hb : ∀ i, Antitone (Q i)) (hey : ∀ i, ⨆ n, Q i n = ⊤)
    (hl : Surjective (filtrationDiagonal P c))
    (hi : ∀ i n, Injective (Subquotient.map f (h i n) (h i (n + 1))))
    (hgs : ∀ i, ∀ n < c i, Surjective (Subquotient.map f (h i n) (h i (n + 1))))
    (hs : Set.BijOn f (intersectionStep P c) (intersectionStep Q c)) :
    Bijective f ∧ ∀ i n, (P i n).map f = Q i n := by
  have he (i : ι) (n : ℤ) : (Q i n).comap f = P i n := by
    refine le_antisymm (fun x hx ↦ ?_) (h i n)
    exact f.mem_of_injective_grades (ha i) (hex i) (h i) (fun j _ ↦ hi i j)
      fun _ hj ↦ hb i hj hx
  have hu := f.surjective_of_surjOn_intersectionStep h hb hey hl hgs hs.surjOn
  refine ⟨⟨?_, hu⟩, fun i n ↦ ?_⟩
  · rw [← ker_eq_bot]
    refine eq_bot_iff.mpr fun x hx ↦ hs.injOn ?_ (zero_mem _) ?_
    · refine (mem_intersectionStep _).mpr fun i ↦ ?_
      rw [← he, mem_comap, mem_ker.mp hx]
      exact zero_mem _
    · rw [mem_ker.mp hx, map_zero]
  · rw [← he, map_comap_eq_of_surjective hu]

end LinearMap
