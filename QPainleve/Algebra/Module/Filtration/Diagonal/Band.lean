/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Weighted
public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.BaseChange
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

/-- Compare adjacent weighted cuts before and after scalar extension. At a
surjective cut the earlier flat grades ensure the next row numerators
stay embedded, even over a nonflat coefficient algebra. -/
theorem Subquotient.piBaseChangeEquiv_comp_weightedBand [Finite ι]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    (hex : ∀ i, ⨆ j, F i j = ⊤) (l : ι → ℤ) (b : ι → ℕ) (k : ℕ)
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (F i (l i - (k : ℤ) * b i)).mkQ))
    (hf : ∀ i, ∀ j < l i - ((k + 1 : ℕ) : ℤ) * b i,
      Module.Flat R ((F i j).Subquotient (F i (j + 1))))
    (S : Type*) [Ring S] [Algebra R S] :
    let W (a : ℕ) := fun i ↦ F i (l i - (a : ℤ) * b i)
    let h : W k ≤ W (k + 1) := fun i ↦ ha i (by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      omega)
    let hi := fun i ↦ (isPure_subtype_of_flat_grades (ha i) (hex i) (hf i)).lTensor_injective S
    let hl := independentLifts_of_surjective_pi_mkQ (W (k + 1)) (W k) h hs
    let he := baseChange_iInf_of_surjective_pi_mkQ S (W k) hs
    (piBaseChangeEquiv S h hi).toLinearMap ∘ₗ (simultaneous (W (k + 1)) (W k)).baseChange S =
      simultaneous (fun i ↦ (W (k + 1) i).baseChange S) (fun i ↦ (W k i).baseChange S) ∘ₗ
        (hl.recomputedEquiv S (fun i ↦ h i) (fun i _ ↦ hi i) he).symm.toLinearMap :=
  piBaseChangeEquiv_comp_simultaneous S _ _ _ _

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
