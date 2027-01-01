/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.BaseChange
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Partial
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.RingTheory.Flat.Pi

/-! # Weighted intersections and their adjacent intervals after base change

For a bound at which the diagonal is surjective, widths at
different rows can grow at different rates. A zero width is allowed when
the corresponding bound is already low enough. The base change may be
nonflat.
-/

public section

namespace Submodule

open Module Subquotient

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Compare simultaneous restriction between two ordered filtration cuts
before and after scalar extension. Exhaustivity and flat earlier grades
give the row embeddings, and surjectivity at the tighter cut gives
independent lifts and the comparison of the tighter intersections. -/
theorem Subquotient.piBaseChangeEquiv_comp_filtrationBand [Finite ι]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤) {m c : ι → ℤ} (h : m ≤ c)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (F i (c i)).mkQ))
    (hf : ∀ i, ∀ j < m i, Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (S : Type*) [Ring S] [Algebra R S] :
    let P := fun i ↦ F i (m i)
    let Q := fun i ↦ F i (c i)
    let hl : Q ≤ P := fun i ↦ ha i (h i)
    let hi := fun i ↦ (isPure_subtype_of_flat_grades (ha i) (hex i) (hf i)).lTensor_injective S
    let hu := independentLifts_of_surjective_pi_mkQ P Q hl hs
    let he := baseChange_iInf_of_surjective_pi_mkQ S Q hs
    (piBaseChangeEquiv S hl hi).toLinearMap ∘ₗ (simultaneous P Q).baseChange S =
      simultaneous (fun i ↦ (P i).baseChange S) (fun i ↦ (Q i).baseChange S) ∘ₗ
        (hu.recomputedEquiv S (fun i ↦ hl i) (fun i _ ↦ hi i) he).symm.toLinearMap :=
  piBaseChangeEquiv_comp_simultaneous S _ _ _ _

/-- On changing only the rows in a set, a surjective diagonal at the
tighter cut splits off the product of those intervals from the looser
intersection. The splitting exists on the recomputed intersections after
every coefficient change, including nonflat ones. -/
theorem exists_linearEquiv_prod_filtrationInterval_baseChange
    {F : ι → ℤ → Submodule R M} {a c : ι → ℤ}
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

variable [Fintype ι]
    {r : ℕ} {F : ι → ℤ → Submodule R M} {c : ι → ℤ}
    (H : HasDiagonalRank (fun i ↦ F i (c i)) r) (ha : ∀ i, Antitone (F i))
    (hf : ∀ i, ∀ j < c i, Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, ∀ j < c i, Projective R ((F i j).Subquotient (F i (j + 1))))
    {d : ι → ℕ} (hd : ∀ i, ∀ j < c i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((F i j).Subquotient (F i (j + 1))) p = d i)

include H ha hf hp hd

/-- The same threshold and ranks work over every coefficient algebra.
The adjacent band map is the canonical simultaneous restriction on
recomputed intersections. -/
theorem eventually_weighted_baseChange (hex : ∀ i, ⨆ j, F i j = ⊤)
    (l : ι → ℤ) (b : ι → ℕ) (hb : ∀ i, b i = 0 → l i ≤ c i)
    {e : ℤ} (he : (r : ℤ) = e - ∑ i, c i * (d i : ℤ)) :
    ∃ n : ℕ, ∀ k : ℕ, n ≤ k → ∃ s : ℕ,
      (s : ℤ) = e - (∑ i, l i * (d i : ℤ)) + k * ∑ i, (b i : ℤ) * d i ∧
      ∀ (S : Type*) [CommRing S] [Algebra R S],
        let W (a : ℕ) := fun i ↦ (F i (l i - (a : ℤ) * b i)).baseChange S
        HasDiagonalRank (W k) s ∧ Function.Bijective (simultaneous (W (k + 1)) (W k)) := by
  obtain ⟨n, hn⟩ := H.eventually_weighted ha hf hp hd l b hb he
  refine ⟨n, fun k hk ↦ ?_⟩
  obtain ⟨hl, s, hs, hr⟩ := hn k hk
  let W (a : ℕ) := fun i ↦ F i (l i - (a : ℤ) * b i)
  have hw : W k ≤ W (k + 1) := by
    intro i
    apply ha i
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega
  have ht (i : ι) : Module.Flat R (M ⧸ W k i) := by
    apply flat_quotient_of_flat_grades (ha i) (hex i)
    intro j hj
    have := hp i j (hj.trans_le (hl i))
    infer_instance
  exact ⟨s, hr, fun S _ _ ↦ ⟨hs.baseChange S,
    simultaneous_bijective_baseChange S hw hs.surjective⟩⟩

end HasDiagonalRank

end Submodule
