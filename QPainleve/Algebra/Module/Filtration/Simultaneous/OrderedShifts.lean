/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Noetherian.Orzech
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Orzech

/-! # Simultaneous approximation for ordered filtrations -/

public section

namespace Submodule

variable {K V ι R : Type*} [Ring K] [AddCommGroup V] [Module K V]

private theorem mem_of_apply_mem_of_finite_or_noetherian_grades
    (F : ℤ → Submodule K V) (ha : Antitone F)
    (hex : (⨆ n, F n) = ⊤)
    (hf : (OrzechProperty K ∧ ∀ n, Module.Finite K ((F n).Subquotient (F (n + 1)))) ∨
      ∀ n, IsNoetherian K ((F n).Subquotient (F (n + 1))))
    (T : V ≃ₗ[K] V) (hT : ∀ n, (F n).map T.toLinearMap = F n)
    {C : Submodule K V} (hC : C.map T.toLinearMap ≤ C) {c : ℤ} (hc : F c ≤ C)
    {x : V} (hx : T x ∈ C) : x ∈ C := by
  obtain ⟨n, hn⟩ := (mem_iSup_of_directed F ha.directed_le (x := x)).mp (by rw [hex]; exact mem_top)
  have hle : F (max n c) ≤ F n ⊓ C :=
    le_inf (ha (le_max_left ..)) ((ha (le_max_right ..)).trans hc)
  have hs := factor_surjective (comap_mono (f := (F n).subtype) hle)
  have hinj (f : Module.End K ((F n).Subquotient (F n ⊓ C))) :
      Function.Surjective f → Function.Injective f := by
    rcases hf with ⟨hK, hf⟩ | hf
    · have : Module.Finite K ((F n).Subquotient (F (max n c))) :=
        finite_filtrationInterval (fun j _ _ ↦ ha (by omega)) (le_max_left n c) (fun j _ _ ↦ hf j)
      have := Module.Finite.of_surjective _ hs
      exact OrzechProperty.injective_of_surjective_endomorphism f
    · have : IsNoetherian K ((F n).Subquotient (F (max n c))) :=
        isNoetherian_filtrationInterval (fun j _ _ ↦ ha (by omega)) (le_max_left n c)
          (fun j _ _ ↦ hf j)
      have := isNoetherian_of_surjective _ (LinearMap.range_eq_top.mpr hs)
      exact IsNoetherian.injective_of_surjective_endomorphism f
  have he : (F n ⊓ C).map T.toLinearMap = F n ⊓ C :=
    map_eq_self_of_injective_of_surjective_subquotient hinj inf_le_left
      (map_le_iff_le_comap.mp ((map_inf_le _).trans (inf_le_inf (hT n).le hC))) (hT n)
  obtain ⟨y, hy, hyx⟩ := he.ge (show T x ∈ F n ⊓ C from ⟨(hT n).le ⟨x, hn, rfl⟩, hx⟩)
  exact T.injective hyx ▸ hy.2

/-- A stable submodule containing a filtration step is invariant under the inverse
automorphism if the filtration is exhaustive and has finite successive quotients. -/
theorem mem_of_apply_mem_of_finite_grades [OrzechProperty K]
    (F : ℤ → Submodule K V) (ha : Antitone F)
    (hex : (⨆ n, F n) = ⊤) (hf : ∀ n, Module.Finite K ((F n).Subquotient (F (n + 1))))
    (T : V ≃ₗ[K] V) (hT : ∀ n, (F n).map T.toLinearMap = F n)
    {C : Submodule K V} (hC : C.map T.toLinearMap ≤ C) {c : ℤ} (hc : F c ≤ C)
    {x : V} (hx : T x ∈ C) : x ∈ C :=
  mem_of_apply_mem_of_finite_or_noetherian_grades F ha hex (Or.inl ⟨inferInstance, hf⟩)
    T hT hC hc hx

/-- Prescribed residues at finitely many exhaustive filtrations can be attained
simultaneously if each has Noetherian grades or finite grades over an Orzech
ring and admits an automorphism preserving its steps and raising every other
filtration of lower or equal rank. -/
theorem exists_simultaneous_approximation_of_ordered_shifts_of_finite_or_noetherian_grades
    [LinearOrder R]
    (F : ι → ℤ → Submodule K V) (s : Finset ι) (ha : ∀ i ∈ s, Antitone (F i))
    (hex : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, (OrzechProperty K ∧ ∀ n, Module.Finite K ((F i n).Subquotient (F i (n + 1)))) ∨
      ∀ n, IsNoetherian K ((F i n).Subquotient (F i (n + 1))))
    (r : ι → R)
    (hT : ∀ i ∈ s, ∃ T : V ≃ₗ[K] V, (∀ n, (F i n).map T.toLinearMap = F i n) ∧
      ∀ j ∈ s, j ≠ i → r j ≤ r i → ∀ n, (F j n).map T.toLinearMap ≤ F j (n + 1))
    (c : ι → ℤ) (x : ι → V) : ∃ y, ∀ i ∈ s, x i - y ∈ F i (c i) := by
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
    have hb : B.map T.toLinearMap ≤ B := by
      refine le_iInf fun j ↦ le_iInf fun hj ↦ ?_
      exact (map_mono (iInf₂_le j hj)).trans ((shift j hj _).trans (ha' j hj (by omega)))
    have stable : (F i (c i) ⊔ B).map T.toLinearMap ≤ F i (c i) ⊔ B := by
      rw [map_sup, ht]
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
          (shift j hj _ ⟨z, hz j hj, rfl⟩)
    obtain ⟨l, hl⟩ := exists_mem_intersectionStep_of_iSup_eq_top
      (P := fun j : s ↦ F j) (fun j ↦ ha' j j.property) (fun j ↦ he' j j.property) (x i - y)
    let D := fun j : s ↦ (c j - l j).toNat
    obtain ⟨u, hu', v, hv, he⟩ := mem_sup.mp (corr (s.attach.sup D) (x i - y) (by
      intro j hj
      have : D ⟨j, hj⟩ ≤ s.attach.sup D := Finset.le_sup (Finset.mem_attach ..)
      change (c j - l ⟨j, hj⟩).toNat ≤ s.attach.sup D at this
      exact ha' j hj (by omega) ((mem_intersectionStep _).mp hl ⟨j, hj⟩)))
    refine ⟨y + v, fun j hj ↦ ?_⟩
    rw [sub_add_eq_sub_sub]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rwa [← he, add_sub_cancel_right]
    · exact (F j (c j)).sub_mem (hy j hj) ((mem_iInf _).mp ((mem_iInf _).mp hv j) hj)

/-- Prescribed residues at finitely many exhaustive filtrations can be attained
simultaneously if each has finite successive quotients and admits an automorphism
preserving its steps and raising every other filtration of lower or equal rank. -/
theorem exists_simultaneous_approximation_of_ordered_shifts [OrzechProperty K] [LinearOrder R]
    (F : ι → ℤ → Submodule K V) (s : Finset ι) (ha : ∀ i ∈ s, Antitone (F i))
    (hex : ∀ i ∈ s, (⨆ n, F i n) = ⊤)
    (hf : ∀ i ∈ s, ∀ n, Module.Finite K ((F i n).Subquotient (F i (n + 1))))
    (r : ι → R)
    (hT : ∀ i ∈ s, ∃ T : V ≃ₗ[K] V, (∀ n, (F i n).map T.toLinearMap = F i n) ∧
      ∀ j ∈ s, j ≠ i → r j ≤ r i → ∀ n, (F j n).map T.toLinearMap ≤ F j (n + 1))
    (c : ι → ℤ) (x : ι → V) : ∃ y, ∀ i ∈ s, x i - y ∈ F i (c i) :=
  exists_simultaneous_approximation_of_ordered_shifts_of_finite_or_noetherian_grades F s ha hex
    (fun i hi ↦ Or.inl ⟨inferInstance, hf i hi⟩) r hT c x

end Submodule
