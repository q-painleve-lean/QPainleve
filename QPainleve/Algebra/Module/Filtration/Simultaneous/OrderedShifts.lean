/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Intersection
import QPainleve.Order.Int
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Orzech

/-! # Simultaneous approximation for ordered filtrations -/

public section

namespace Submodule

variable {K V ι R : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- An endomorphism mapping each step up to and including `c` onto itself reflects membership
in any stable submodule containing step `c` of an exhaustive filtration if the grades below `c`
are Noetherian or finite over an Orzech ring. -/
theorem mem_of_apply_mem_of_finite_or_noetherian_grades
    (F : ℤ → Submodule K V) (ha : Antitone F)
    (hex : (⨆ n, F n) = ⊤) {c : ℤ}
    (hf : (OrzechProperty K ∧ ∀ n, n < c → Module.Finite K ((F n).Subquotient (F (n + 1)))) ∨
      ∀ n, n < c → IsNoetherian K ((F n).Subquotient (F (n + 1))))
    (T : Module.End K V) (hT : ∀ n, n ≤ c → (F n).map T = F n)
    {C : Submodule K V} (hC : C.map T ≤ C) (hc : F c ≤ C)
    {x : V} (hx : T x ∈ C) : x ∈ C := by
  obtain ⟨m, hm⟩ := (mem_iSup_of_directed F ha.directed_le (x := x)).mp (by rw [hex]; exact mem_top)
  let n := min m c
  have hn : x ∈ F n := ha (min_le_left m c) hm
  have hnc : n ≤ c := min_le_right m c
  have hs := factor_surjective (comap_mono (f := (F n).subtype) hc)
  have hinj (f : Module.End K ((F n).Subquotient C)) :
      Function.Surjective f → Function.Injective f := by
    rcases hf with ⟨hK, hf⟩ | hf
    · have : Module.Finite K ((F n).Subquotient (F c)) :=
        finite_filtrationInterval (fun j _ _ ↦ ha (by omega)) hnc
          (fun j _ _ ↦ hf j (by omega))
      have := Module.Finite.of_surjective _ hs
      exact OrzechProperty.injective_of_surjective_endomorphism f
    · have : IsNoetherian K ((F n).Subquotient (F c)) :=
        isNoetherian_filtrationInterval (fun j _ _ ↦ ha (by omega)) hnc
          (fun j _ _ ↦ hf j (by omega))
      have := isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hs)
      exact IsNoetherian.injective_of_surjective_endomorphism f
  exact inf_comap_le_of_injective_of_surjective_subquotient hinj
    (map_le_iff_le_comap.mp hC) (hT n hnc) ⟨hn, hx⟩

/-- Prescribed residues at finitely many exhaustive filtrations can be attained
simultaneously if each has Noetherian grades or finite grades over an Orzech
ring below its cut and admits an endomorphism mapping its steps onto themselves
and raising every other filtration of lower or equal rank. Both shift laws are required
only up to and including the respective cuts. -/
theorem exists_simultaneous_approximation_of_ordered_shifts_of_finite_or_noetherian_grades
    [LinearOrder R]
    (F : ι → ℤ → Submodule K V) (s : Finset ι) (ha : ∀ i ∈ s, Antitone (F i))
    (hex : ∀ i ∈ s, (⨆ n, F i n) = ⊤) (c : ι → ℤ)
    (hf : ∀ i ∈ s,
      (OrzechProperty K ∧ ∀ n, n < c i → Module.Finite K ((F i n).Subquotient (F i (n + 1)))) ∨
      ∀ n, n < c i → IsNoetherian K ((F i n).Subquotient (F i (n + 1))))
    (r : ι → R)
    (hT : ∀ i ∈ s, ∃ T : Module.End K V, (∀ n, n ≤ c i → (F i n).map T = F i n) ∧
      ∀ j ∈ s, j ≠ i → r j ≤ r i → ∀ n, n ≤ c j → (F j n).map T ≤ F j (n + 1))
    (x : ι → V) : ∃ y, ∀ i ∈ s, x i - y ∈ F i (c i) := by
  classical
  induction s using Finset.induction_on_max_value r with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi hr ih =>
    have ha' (j) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have he' (j) (hj : j ∈ s) := hex j (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy⟩ := ih ha' he' (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) fun j hj ↦ by
      obtain ⟨T, ht, hu⟩ := hT j (Finset.mem_insert_of_mem hj)
      exact ⟨T, ht, fun k hk ↦ hu k (Finset.mem_insert_of_mem hk)⟩
    obtain ⟨T, ht, hu⟩ := hT i (Finset.mem_insert_self ..)
    have shift (j) (hj : j ∈ s) :=
      hu j (Finset.mem_insert_of_mem hj) (by rintro rfl; contradiction) (hr j hj)
    let B := ⨅ j ∈ s, F j (c j)
    have hb : B.map T ≤ B := by
      refine le_iInf fun j ↦ le_iInf fun hj ↦ ?_
      exact (map_mono (iInf₂_le j hj)).trans ((shift j hj _ le_rfl).trans (ha' j hj (by omega)))
    have stable : (F i (c i) ⊔ B).map T ≤ F i (c i) ⊔ B := by
      rw [map_sup, ht _ le_rfl]
      exact sup_le_sup_left hb _
    -- Each application reduces the common deficit at the other filtrations by one.
    have corr (d : ℕ) (z : V) (hz : ∀ j ∈ s, z ∈ F j (c j - d)) : z ∈ F i (c i) ⊔ B := by
      induction d generalizing z with
      | zero => exact mem_sup_right (by simpa [B, mem_iInf] using hz)
      | succ d ih =>
        have hi' := Finset.mem_insert_self i s
        apply mem_of_apply_mem_of_finite_or_noetherian_grades (F i) (ha i hi') (hex i hi')
          (hf i hi') T ht stable le_sup_left
        refine ih _ fun j hj ↦ ?_
        exact ha' j hj (by omega : c j - d ≤ c j - ↑(d + 1 : ℕ) + 1)
          (shift j hj (c j - ↑(d + 1 : ℕ)) (by omega) ⟨z, hz j hj, rfl⟩)
    obtain ⟨l, hl⟩ := exists_mem_intersectionStep_of_iSup_eq_top
      (P := fun j : s ↦ F j) (fun j ↦ ha' j j.property) (fun j ↦ he' j j.property) (x i - y)
    obtain ⟨d, hd⟩ := Int.exists_uniform_lower (l - fun j : s ↦ c j)
    obtain ⟨u, hu', v, hv, he⟩ := mem_sup.mp (corr d (x i - y) (by
      intro j hj
      have : -(d : ℤ) ≤ l ⟨j, hj⟩ - c j := hd ⟨j, hj⟩
      exact ha' j hj (by omega) ((mem_intersectionStep _).mp hl ⟨j, hj⟩)))
    refine ⟨y + v, fun j hj ↦ ?_⟩
    rw [sub_add_eq_sub_sub]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [← he, add_sub_cancel_right]
    · exact (F j (c j)).sub_mem (hy j hj) ((mem_iInf _).mp ((mem_iInf _).mp hv j) hj)

end Submodule
