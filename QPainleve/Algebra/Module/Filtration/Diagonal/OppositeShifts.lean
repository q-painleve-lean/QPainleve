/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Algebra.Module.Submodule.Directed.Cover

/-!
# Diagonal finiteness by splitting a family of filtrations

Separate the filtrations by the signs of their shifts under one automorphism.
If approximation holds on either side separately then relaxing just the
positive side suffices for simultaneous approximation. The negative side
needs finite grades only in one translated band for this step.
-/

public section

namespace Submodule

variable {ι κ R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Finite ι] [Finite κ] {F : ι → ℤ → Submodule R M} {G : κ → ℤ → Submodule R M}

section

variable
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hg : ∀ j, Antitone (G j)) (hex : ∀ j, (⨆ n, G j n) = ⊤)
    {T : M ≃ₗ[R] M} {b : κ → ℤ} (hb : ∀ j, b j < 0)
    (hs : ∀ i n, (F i n).map T.toLinearMap ≤ F i n)
    (ht : ∀ j n, (G j n).map T.toLinearMap = G j (n + b j))
    (c : ι → ℤ) (d : κ → ℤ)

include ha he hg hex hb hs ht

/-- A common shift gives a covering after relaxing the first family if the
translated intersection modulo the original second intersection is finite. -/
theorem exists_sup_intersectionStep_eq_top_of_finite
    (hf : Module.Finite R ((intersectionStep G (d + b)).Subquotient (intersectionStep G d))) :
    ∃ k : ℕ, intersectionStep F (fun i ↦ c i - k) ⊔ intersectionStep G d = ⊤ := by
  let a : ι → ℤ := fun _ ↦ -1
  have hn : ∀ i, a i < 0 := fun _ ↦ neg_one_lt_zero
  let A (k : ℕ) := intersectionStep F (c + k • a)
  let B (k : ℕ) := intersectionStep G (d + k • b)
  have hm : Monotone A := monotone_intersectionStep_add_nsmul ha (fun i ↦ (hn i).le) c
  have hea : (⨆ k, A k) = ⊤ := by
    unfold A
    rw [iSup_intersectionStep_add_nsmul ha hn]
    simp [he]
  have heb : (⨆ k, B k) = ⊤ := by
    unfold B
    rw [iSup_intersectionStep_add_nsmul hg hb]
    simp [hex]
  have hta (k) : (A k).map T.toLinearMap ≤ A k :=
    (le_intersectionStep_iff F).mpr fun i ↦
      (map_mono (intersectionStep_le F i)).trans (hs i _)
  have htb (k) : (B k).map T.toLinearMap = B (k + 1) := by
    simp only [B, map_intersectionStep ht, succ_nsmul, add_assoc]
  have : Module.Finite R ((B 1).Subquotient (B 0)) := by
    unfold B
    rw [one_smul, zero_smul, add_zero]
    exact hf
  obtain ⟨k, hk⟩ := exists_sup_eq_top_of_shift hm.directed_le hea heb hta htb
  refine ⟨k, ?_⟩
  have hk' : c + k • a = fun i ↦ c i - k := by ext; simp [a, sub_eq_add_neg]
  simpa only [A, B, hk', zero_smul, add_zero] using hk

/-- A common shift preserving the first family and lowering every bound in the
second makes the two intersections cover the module after a uniform relaxation
of the first family. -/
theorem exists_sup_intersectionStep_eq_top
    (hf : ∀ j n, d j + b j ≤ n → n < d j →
      IsNoetherian R ((G j n).Subquotient (G j (n + 1)))) :
    ∃ k : ℕ, intersectionStep F (fun i ↦ c i - k) ⊔ intersectionStep G d = ⊤ := by
  apply exists_sup_intersectionStep_eq_top_of_finite ha he hg hex hb hs ht c d
  rw [intersectionStep_def, intersectionStep_def]
  have hi (j) : IsNoetherian R ((G j ((d + b) j)).Subquotient (G j (d j))) :=
    isNoetherian_filtrationInterval (fun _ _ _ ↦ hg j (by omega))
      (add_le_of_nonpos_right (hb j).le) (hf j)
  exact Module.Finite.of_injective _ (Subquotient.simultaneous_injective
    (fun j ↦ G j ((d + b) j)) (fun j ↦ G j (d j)))

end

variable {b : ι → ℤ} {T : M ≃ₗ[R] M}
    (ha : ∀ i, Antitone (F i)) (he : ∀ i, (⨆ n, F i n) = ⊤)
    (hb : ∀ i, b i ≠ 0) (ht : ∀ i n, (F i n).map T.toLinearMap = F i (n + b i))
    (hp : ∀ c : ι → ℤ, ∀ x : ι → M, ∃ y, ∀ i, 0 < b i → x i - y ∈ F i (c i))
    (c : ι → ℤ) (hm : ∀ x : ι → M, ∃ y, ∀ i, b i < 0 → x i - y ∈ F i (c i))

include ha he hb ht hp c hm

/-- Patch the approximations on the two sides of a shift. Bounds at the negative
indices can be left unchanged, even if the positive family is empty. -/
theorem exists_surjective_filtrationDiagonal_of_opposite_shifts
    (hf : ∀ i, b i < 0 → ∀ n, c i + b i ≤ n → n < c i →
      Module.Finite R ((F i n).Subquotient (F i (n + 1)))) :
    ∃ l ≤ c, (∀ i, b i < 0 → l i = c i) ∧ Function.Surjective (filtrationDiagonal F l) := by
  let P := {i // 0 < b i}
  let N := {i // b i < 0}
  let P' (j : N) := F j (c j + b j)
  let Q (j : N) := F j (c j)
  have band : Module.Finite R ((⨅ j, P' j).Subquotient (⨅ j, Q j)) := by
    have hi (j : N) : Module.Finite R ((P' j).Subquotient (Q j)) :=
      finite_filtrationInterval (fun _ _ _ ↦ ha j (by omega))
        (add_le_of_nonpos_right j.property.le) (hf j j.property)
    have hl : Subquotient.IndependentLifts P' Q := by
      refine Subquotient.independentLifts_of_surjective_pi_mkQ P' Q
        (fun j ↦ ha j (add_le_of_nonpos_right j.property.le)) ?_
      intro z
      choose x hx using fun j ↦ Quotient.mk_surjective _ (z j)
      obtain ⟨y, hy⟩ := hm (fun i ↦ if h : b i < 0 then x ⟨i, h⟩ else 0)
      refine ⟨y, funext fun j ↦ ?_⟩
      change Quotient.mk y = z j
      rw [← hx j, eq_comm, Quotient.eq]
      simpa only [dite_eq_left j.property] using hy j j.property
    exact Module.Finite.equiv (Subquotient.simultaneousEquiv P' Q hl).symm
  obtain ⟨k, hk⟩ := exists_sup_intersectionStep_eq_top_of_finite
    (F := fun i : P ↦ F i) (G := fun j : N ↦ F j)
    (fun i ↦ ha i) (fun i ↦ he i) (fun j ↦ ha j) (fun j ↦ he j)
    (T := T) (b := fun j ↦ b j) (fun j ↦ j.property)
    (fun i n ↦ (ht i n).le.trans (ha i (le_add_of_nonneg_right i.property.le)))
    (fun j ↦ ht j) (fun i ↦ c i) (fun j ↦ c j) (by
      rw [intersectionStep_def, intersectionStep_def]; exact band)
  let l i := if 0 < b i then c i - (k : ℤ) else c i
  refine ⟨l, fun i ↦ ?_, fun i hi ↦ ite_eq_right (not_lt.mpr hi.le), fun z ↦ ?_⟩
  · change l i ≤ c i
    unfold l
    split <;> omega
  choose x hx using fun i ↦ Quotient.mk_surjective _ (z i)
  obtain ⟨u, hu⟩ := hp l x
  obtain ⟨v, hv⟩ := hm x
  obtain ⟨p, hpp, q, hqq, heq⟩ := mem_sup.mp (hk.ge (mem_top (x := u - v)))
  refine ⟨u - p, funext fun i ↦ ?_⟩
  rw [filtrationDiagonal_apply, ← hx i, eq_comm, Quotient.eq]
  rcases (hb i).lt_or_gt with hi | hi
  · have h : u - p = v + q := by
      calc
        _ = v + (u - v) - p := by abel
        _ = _ := by rw [← heq]; abel
    rw [h, ← sub_sub, show l i = c i from ite_eq_right (not_lt.mpr hi.le)]
    refine sub_mem (hv i hi) ?_
    exact (mem_intersectionStep _).mp hqq ⟨i, hi⟩
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    refine add_mem (hu i hi) ?_
    simpa only [l, ite_eq_left hi] using (mem_intersectionStep _).mp hpp ⟨i, hi⟩

/-- The diagonal cokernel is finitely generated if positive shifts have finite
grades below the cut and negative shifts have finite grades in the single
band immediately below the cut. -/
theorem finite_cokernel_filtrationDiagonal_of_opposite_shifts
    (hf : ∀ i, 0 < b i → ∀ n, n < c i → Module.Finite R ((F i n).Subquotient (F i (n + 1))))
    (hn : ∀ i, b i < 0 → ∀ n, c i + b i ≤ n → n < c i →
      Module.Finite R ((F i n).Subquotient (F i (n + 1)))) :
    Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c)) := by
  obtain ⟨l, hl, heq, hs⟩ := exists_surjective_filtrationDiagonal_of_opposite_shifts
    ha he hb ht hp c hm hn
  refine finite_cokernel_filtrationDiagonal_of_le ha hl ?_ ?_
  · intro i
    apply finite_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hl i)
    intro n hle hlt
    rcases (hb i).lt_or_gt with hi | hi
    · exact (hlt.not_ge ((heq i hi).ge.trans hle)).elim
    · exact hf i hi n hlt
  · rw [LinearMap.range_eq_top.mpr hs]
    infer_instance

end Submodule
