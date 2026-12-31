/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Rigidity
public import QPainleve.LinearAlgebra.End.FilteredCentralizer
import QPainleve.LinearAlgebra.Quotient.Diagonal.Restriction
import QPainleve.LinearAlgebra.Quotient.Subquotient.DivisionAlgebra

/-!
# Scalar rigidity at index one over an arbitrary field

Strictness makes the centralizer preserving the zero steps a division
algebra. Both the diagonal and every graded piece carry its action.
Restriction of scalars therefore makes the index and all grade dimensions
multiples of the dimension of this algebra. In particular index one forces
the scalar conclusion without an algebraically closed ground field.
-/

public section

open LinearMap Module Module.End

namespace Submodule.IsIndexStable

variable {ι Λ K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {A : Λ → Module.End K M} {P : ι → ℤ → Submodule K M}
    [FiniteDimensional K ((∀ i, M ⧸ P i 0) ⧸ LinearMap.range (filtrationDiagonal P 0))]
    (hp : IsIndexStable A (fun i ↦ P i 0))
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hs : (⨅ i, ⨅ n, P i n) = ⊥)
    (hf : ∀ i n, FiniteDimensional K ((P i n).Subquotient (P i (n + 1))))
    (ht : ∀ i n, ∃ l, (P i 0).map (A l) = P i n)

local notation "E" => filteredCentralizer A (fun i ↦ P i 0)

include hp ha hex hs hf ht

section Positive

variable (hi : 0 < (filtrationDiagonal P 0).index)

include hi

/-- Every nonzero element of the filtered centralizer is invertible
inside the same algebra. -/
theorem isUnit_or_eq_zero_filteredCentralizer (f : E) : IsUnit f ∨ f = 0 := by
  refine or_iff_not_imp_right.mpr fun hne ↦ ?_
  obtain ⟨hc, hm⟩ := mem_filteredCentralizer_iff.mp f.property
  obtain ⟨hb, he⟩ := hp.bijective_of_shifts hp hi rfl ha hex hs hf (fun _ _ ↦ rfl)
    (fun i n ↦ (ht i n).imp fun _ h ↦ ⟨h, h⟩) (fun h ↦ hne (Subtype.ext h)) hc hm
  exact (isUnit_filteredCentralizer_iff f).mpr ⟨hb, fun i ↦ he i 0⟩

/-- The dimension of the filtered centralizer divides the index. -/
theorem finrank_filteredCentralizer_dvd_index :
    (finrank K E : ℤ) ∣ (filtrationDiagonal P 0).index := by
  rw [filtrationDiagonal_def]
  exact (E).finrank_dvd_index_pi_mkQ (hp.isUnit_or_eq_zero_filteredCentralizer ha hex hs hf ht hi)
    (fun i ↦ P i 0) filteredCentralizer_le_endPreserving

/-- At positive index the filtered centralizer is finite dimensional
even when the ambient module is infinite dimensional. -/
theorem finite_filteredCentralizer : Module.Finite K E := by
  have hd := hp.finrank_filteredCentralizer_dvd_index ha hex hs hf ht hi
  exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero fun h ↦ hi.ne' (by simpa [h] using hd))

/-- The same dimension divides the dimension of each subquotient
between two steps, even on different rows. -/
theorem finrank_filteredCentralizer_dvd_finrank_subquotient (i j : ι) (n m : ℤ) :
    finrank K E ∣ finrank K ((P i n).Subquotient (P j m)) := by
  have hv (r : ι) (k : ℤ) : E ≤ (P r k).endPreserving K := by
    obtain ⟨l, hl⟩ := ht r k
    rw [← hl]
    exact filteredCentralizer_le_endPreserving_map r l
  exact (E).finrank_dvd_finrank_subquotient
    (hp.isUnit_or_eq_zero_filteredCentralizer ha hex hs hf ht hi) (hv i n) (hv j m)

/-- A subquotient of dimension coprime to the index rules out
a nonscalar division algebra of intertwiners. -/
theorem filteredCentralizer_eq_bot_of_coprime {i j : ι} {n m : ℤ}
    (hc : Nat.Coprime (filtrationDiagonal P 0).index.natAbs
      (finrank K ((P i n).Subquotient (P j m)))) : E = ⊥ := by
  apply Subalgebra.eq_bot_of_finrank_one
  have hd : finrank K E ∣ (filtrationDiagonal P 0).index.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr
      (hp.finrank_filteredCentralizer_dvd_index ha hex hs hf ht hi)
  exact (hc.of_dvd_left hd).eq_one_of_dvd
    (hp.finrank_filteredCentralizer_dvd_finrank_subquotient ha hex hs hf ht hi i j n m)

end Positive

/-- At index one every endomorphism preserving the zero steps
and commuting with the action is scalar over the ground field itself. -/
theorem filteredCentralizer_eq_bot_of_index_eq_one
    (hi : (filtrationDiagonal P 0).index = 1) : E = ⊥ := by
  have hd := hp.finrank_filteredCentralizer_dvd_index ha hex hs hf ht (by omega)
  rw [hi] at hd
  exact Subalgebra.eq_bot_of_finrank_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))

omit ht in
/-- For stable objects of equal positive index and matching graded dimensions,
a scalar source centralizer bounds the rank of any linear system of
intertwiners respecting the zero steps by one. -/
theorem rank_le_one_of_filteredCentralizer_eq_bot
    {N V : Type*} [AddCommGroup N] [Module K N] [AddCommMonoid V] [Module K V]
    {B : Λ → Module.End K N} {Q : ι → ℤ → Submodule K N}
    (hq : IsIndexStable B (fun i ↦ Q i 0))
    (hi : 0 < (filtrationDiagonal P 0).index)
    (hj : (filtrationDiagonal P 0).index = (filtrationDiagonal Q 0).index)
    (he : E = ⊥)
    (hd : ∀ i n, finrank K ((P i n).Subquotient (P i (n + 1))) =
      finrank K ((Q i n).Subquotient (Q i (n + 1))))
    (hu : ∀ i n, ∃ l, (P i 0).map (A l) = P i n ∧ (Q i 0).map (B l) = Q i n)
    (φ : V →ₗ[K] M →ₗ[K] N) (hφ : Function.Injective φ)
    (hc : ∀ x l, φ x ∘ₗ A l = B l ∘ₗ φ x)
    (hm : ∀ x i, (P i 0).map (φ x) ≤ Q i 0) : Module.rank K V ≤ 1 := by
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  rw [rank_le_one_iff]
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | inr h =>
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hne := (map_ne_zero_iff φ hφ).mpr hx
    have : Nontrivial M := by
      by_contra! h
      exact hne (Subsingleton.elim _ _)
    obtain ⟨hb, hstep⟩ := hp.bijective_of_shifts hq hi hj
      ha hex hs hf hd hu hne (hc x) (hm x)
    refine ⟨x, fun y ↦ ?_⟩
    obtain ⟨c, hcy, _⟩ := (φ x).existsUnique_eq_smul_of_filteredCentralizer_eq_bot hb.1 (hc x)
      he (φ y) (hc y) (by rw [range_eq_top.mpr hb.2]; exact le_top)
      (fun i ↦ (hm y i).trans (hstep i 0).ge)
    exact ⟨c, hφ (by rw [map_smul, hcy])⟩

omit ht in
/-- Any linear system of intertwiners respecting the zero steps has
dimension at most one when both stable objects have index one and the
same graded dimensions. The system can impose further homogeneous
constraints, such as preservation of intermediate flags. -/
theorem rank_le_one_of_index_eq_one
    {N V : Type*} [AddCommGroup N] [Module K N] [AddCommMonoid V] [Module K V]
    {B : Λ → Module.End K N} {Q : ι → ℤ → Submodule K N}
    (hq : IsIndexStable B (fun i ↦ Q i 0))
    (hi : (filtrationDiagonal P 0).index = 1) (hj : (filtrationDiagonal Q 0).index = 1)
    (hd : ∀ i n, finrank K ((P i n).Subquotient (P i (n + 1))) =
      finrank K ((Q i n).Subquotient (Q i (n + 1))))
    (hu : ∀ i n, ∃ l, (P i 0).map (A l) = P i n ∧ (Q i 0).map (B l) = Q i n)
    (φ : V →ₗ[K] M →ₗ[K] N) (hφ : Function.Injective φ)
    (hc : ∀ x l, φ x ∘ₗ A l = B l ∘ₗ φ x)
    (hm : ∀ x i, (P i 0).map (φ x) ≤ Q i 0) : Module.rank K V ≤ 1 := by
  exact hp.rank_le_one_of_filteredCentralizer_eq_bot ha hex hs hf hq (by omega)
    (hi.trans hj.symm) (hp.filteredCentralizer_eq_bot_of_index_eq_one ha hex hs hf
      (fun i n ↦ (hu i n).imp fun _ h ↦ h.1) hi) hd hu φ hφ hc hm

end Submodule.IsIndexStable
