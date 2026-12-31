/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Module.Filtration.Diagonal.Band
public import QPainleve.Algebra.Module.Filtration.Diagonal.Fixed
public import QPainleve.Algebra.Module.Filtration.Diagonal.Raise
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Partial
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Weighted bands over prescribed vertical cuts

Only the vertical rows have weight zero. Surjectivity on these rows lets
one raise their bounds past the reference cut. The kernel of restriction
to the new vertical intervals is again finite projective. Once the moving
rows are sufficiently wide, restriction to each next band is an isomorphism
on the successive quotient, uniformly over coefficient algebras.
-/

public section

namespace Submodule

open Module Subquotient LinearMap

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {c : ι → ℤ} {r : ℕ}

/-- On changing only the rows in a set, a surjective diagonal at the
tighter cut splits off the product of those intervals from the looser
intersection. The splitting exists on the recomputed intersections after
every coefficient change, including nonflat ones. -/
theorem exists_linearEquiv_prod_filtrationInterval_baseChange {a : ι → ℤ}
    (ha : ∀ i j, a i ≤ j → j < c i → F i (j + 1) ≤ F i j) (h : a ≤ c)
    {s : Set ι} [Finite s] (hs : ∀ i ∉ s, c i ≤ a i)
    (hp : ∀ i ∈ s, ∀ j ∈ Set.Ico (a i) (c i),
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (S : Type*) [Ring S] [Algebra R S]
    (hd : Function.Surjective (LinearMap.pi fun i ↦ ((F i (c i)).baseChange S).mkQ))
    (hi : ∀ i ∈ s, Function.Injective ((F i (a i)).subtype.lTensor S)) :
    let P i := (F i (a i)).baseChange S
    let Q i := (F i (c i)).baseChange S
    ∃ e : ↥(⨅ i, P i) ≃ₗ[S] ↥(⨅ i, Q i) × (∀ i : s, (P i).Subquotient (Q i)),
      (∀ x, (e.symm (x, 0)).val = x.val) ∧
      ∀ x (i : s), (e x).2 i = restriction P Q x i := by
  intro P Q
  have hc (i) := filtrationInterval_le_of_steps (ha i) (h i)
  have ht (i : s) : Projective S ((P i).Subquotient (Q i)) := by
    have := projective_filtrationInterval (F := F i) (R := R)
      (ha i) (h i) fun j hj hk ↦ hp i i.property j ⟨hj, hk⟩
    exact Projective.of_equiv
      (baseChangeSubquotientEquiv (hi i i.property) (Or.inl (hc i)))
  have hl : Q ≤ P := fun i ↦ baseChange_mono S (hc i)
  refine exists_linearEquiv_prod_restriction hl (fun i hi ↦ ?_)
    (surjective_restriction_of_surjective_pi_mkQ P Q hl hd)
  exact baseChange_mono S (by rw [(h i).antisymm (hs i hi)])

namespace HasDiagonalRank

variable [Fintype ι] [Nontrivial R] (H : HasDiagonalRank (fun i ↦ F i (c i)) r)
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ j, F i j = ⊤)
    (l : ι → ℤ) (b : ι → ℕ) {d : ι → ℕ}
    (hf : ∀ i, ∀ j < (if b i = 0 then max (l i) (c i) else c i),
      Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j < (if b i = 0 then max (l i) (c i) else c i),
      Projective R ((F i j).Subquotient (F i (j + 1))))
    (hd : ∀ i, ∀ j < (if b i = 0 then max (l i) (c i) else c i), ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ))

include H ha hex hf hp hd he

/-- Fixed rows may be tightened beyond the reference cut provided they
admit simultaneous lifts. A single threshold works for all coefficient
algebras, with the original signed index. From this threshold on,
relaxing any of the fixed rows gives a split presentation of the
tighter band by the finite intervals on the fixed rows. -/
theorem eventually_weighted_baseChange_of_surjective_fixed
    (hs : Function.Surjective (LinearMap.pi fun i ↦
      (if b i = 0 then F i (l i) else ⊤).mkQ)) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k → ∃ t : ℕ,
      (t : ℤ) = e - (∑ i, l i * (d i : ℤ)) + k * ∑ i, (b i : ℤ) * d i ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S],
        let W (a : ℕ) := fun i ↦ (F i (l i - (a : ℤ) * b i)).baseChange S
        HasDiagonalRank (W k) t ∧ Function.Bijective (simultaneous (W (k + 1)) (W k)) ∧
        ∀ a : ι → ℤ, (∀ i, b i = 0 → a i ≤ l i) →
          let P i := (F i (if b i = 0 then a i else l i - (k : ℤ) * b i)).baseChange S
          ∃ E : ↥(⨅ i, P i) ≃ₗ[S] ↥(⨅ i, W k i) ×
              (∀ i : {i // b i = 0}, (P i).Subquotient (W k i)),
            (∀ x, (E.symm (x, 0)).val = x.val) ∧
            ∀ x (i : {i // b i = 0}), (E x).2 i = restriction P (W k) x i := by
  let m i := if b i = 0 then max (l i) (c i) else c i
  have hcm : c ≤ m := by intro i; unfold m; split <;> simp
  have hq : Module.Finite R ((∀ i, M ⧸ F i (m i)) ⧸ LinearMap.range (filtrationDiagonal F m)) := by
    apply finite_cokernel_filtrationDiagonal_of_le ha hcm
    · exact fun i ↦ finite_filtrationInterval (F := F i) (fun j _ _ ↦ ha i (by omega))
        (hcm i) (fun j _ hj ↦ hf i j hj)
    · rw [filtrationDiagonal_def, range_eq_top.mpr H.surjective]
      infer_instance
  have hl (i) (hi : b i = 0) : l i ≤ m i := by simp [m, hi]
  obtain ⟨n, ham, hn⟩ := (exists_surjective_filtrationDiagonal_weighted_iff ha hl
    (fun i _ ↦ hex i)).mpr hs
  let a i := l i - (n : ℤ) * b i
  have ht (i) (j : ℤ) (hj : j ∈ Set.Ico (min (a i) (c i)) (max (a i) (c i))) : j < m i :=
    hj.2.trans_le (max_le (ham i) (hcm i))
  obtain ⟨t, hrank, ht'⟩ := H.of_surjective_index (l := a) (fun i j _ _ ↦ ha i (by omega)) hn
    (fun i j hj ↦ hf i j (ht i j hj)) (fun i j hj ↦ hp i j (ht i j hj))
    d (fun i j hj ↦ hd i j (ht i j hj)) he
  obtain ⟨N, hN⟩ := hrank.eventually_weighted_baseChange ha
    (fun i j hj ↦ hf i j (hj.trans_le (ham i))) (fun i j hj ↦ hp i j (hj.trans_le (ham i)))
    (fun i j hj ↦ hd i j (hj.trans_le (ham i))) hex l b
    (fun i hi ↦ by simp [a, hi]) ht'
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨s, hs', hS⟩ := hN k hk
  refine ⟨s, hs', fun S _ _ ↦ ?_⟩
  obtain ⟨hW, hnext⟩ := hS S
  refine ⟨hW, hnext, fun z hz ↦ ?_⟩
  let v i := l i - (k : ℤ) * b i
  let w i := if b i = 0 then z i else v i
  have hw : w ≤ v := by
    intro i
    unfold w
    split
    · simpa [v, ‹b i = 0›] using hz i ‹_›
    · exact le_rfl
  have hvm (i) (hi : b i = 0) : v i ≤ m i := by simp [v, m, hi]
  apply exists_linearEquiv_prod_filtrationInterval_baseChange (fun i j _ _ ↦ ha i (by omega)) hw
    (s := {i | b i = 0}) (fun i hi ↦ le_of_eq (ite_eq_right hi).symm)
    (fun i hi j hj ↦ hp i j (hj.2.trans_le (hvm i hi))) S hW.surjective
  intro i hi
  refine (isPure_subtype_of_flat_grades (ha i) (hex i) ?_).lTensor_injective S
  intro j hj
  have := hp i j (hj.trans_le ((hw i).trans (hvm i hi)))
  infer_instance

end HasDiagonalRank

end Submodule
