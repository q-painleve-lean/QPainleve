/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Tails
public import QPainleve.LinearAlgebra.Finsupp.Shift
import QPainleve.Order.IntegerTails

/-! # Index of a diagonal with opposite shift-invariant steps

For two nonzero steps, finiteness of the common intersection forces both
tails to have integer endpoints. The signed index then records the
overlap or the gap.
-/

public section

open LinearMap Module Finsupp Set

namespace Submodule

variable {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (e : M ≃ₗ[K] (ℤ →₀ K))
    {X : Module.End K (ℤ →₀ K)} {u : ℤ → K} (hu : Function.Injective u)
    (hX : ∀ j, X (single j 1) = u j • single j 1)
    {F : (ℤ →₀ K) → (ℤ →₀ K)} (hF : ∀ j, ∃ u : Kˣ, F (single j 1) = (u : K) • single (j + 1) 1)
    {P : ι → Submodule K M} {a b : ι} (hab : a ≠ b)
    (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)

local notation "A" => (map (LinearEquiv.toLinearMap e) (P a))
local notation "B" => (map (LinearEquiv.toLinearMap e) (P b))

variable (ha : MapsTo X ((P a).map e.toLinearMap) ((P a).map e.toLinearMap))
    (hb : MapsTo X ((P b).map e.toLinearMap) ((P b).map e.toLinearMap))
    (hna : ((P a).map e.toLinearMap) ≠ ⊥) (hnb : ((P b).map e.toLinearMap) ≠ ⊥)
    (hf : MapsTo F ((P a).map e.toLinearMap) ((P a).map e.toLinearMap))
    (hg : ∀ x, F x ∈ ((P b).map e.toLinearMap) → x ∈ ((P b).map e.toLinearMap))

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

include hu hX hF ht ha hb hna hnb hf hg

/-- The nonzero forward and backward invariant steps have integer
endpoints as soon as the diagonal has finite kernel. No separation of
either filtration is required. -/
theorem exists_supported_tails_of_shift [FiniteDimensional K (ker D)] :
    ∃ p q : ℤ, A = supported K K (Ici p) ∧ B = supported K K (Iic q) := by
  have he := (A).eq_supported_of_diagonal hu hX ha
  have he' := (B).eq_supported_of_diagonal hu hX hb
  have hc := (finite_ker_pi_mkQ_iff_of_supported ht e he he').mp inferInstance
  have hback : ∀ j, ∃ c : K, F (single j 1) = c • single (j + 1) 1 := fun j ↦ by
    obtain ⟨u, h⟩ := hF j
    exact ⟨u, h⟩
  obtain ⟨p, q, hp, hq⟩ := (isUpperSet_single_mem_of_shift hF hf).exists_endpoints_of_finite_inter
    (isLowerSet_single_mem_of_shift hback hg) hc
    (exists_single_mem_of_diagonal hu hX ha hna) (exists_single_mem_of_diagonal hu hX hb hnb)
  exact ⟨p, q, he.trans (congrArg (supported K K) hp),
    he'.trans (congrArg (supported K K) hq)⟩

include hab

/-- With both endpoints present the index is the signed length of the
integer interval. The cokernel is automatically finite. -/
theorem exists_index_eq_of_diagonal_shift [FiniteDimensional K (ker D)] :
    ∃ p q : ℤ, A = supported K K (Ici p) ∧ B = supported K K (Iic q) ∧
      FiniteDimensional K ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ∧
      (D).index = q - p + 1 := by
  obtain ⟨p, q, hp, hq⟩ := exists_supported_tails_of_shift e hu hX hF ht ha hb hna hnb hf hg
  refine ⟨p, q, hp, hq, (finite_pi_mkQ_of_tails ht e hp hq hab).2, ?_⟩
  simpa only [finrank_self, Nat.cast_one, mul_one] using index_pi_mkQ_of_tails hab ht e hp hq

/-- A common eigenline is equivalent to positive index. -/
theorem index_pos_iff_of_diagonal_shift [FiniteDimensional K (ker D)] :
    0 < (D).index ↔ ∃ j, single j 1 ∈ A ∧ single j 1 ∈ B := by
  obtain ⟨p, q, hp, hq, _, he⟩ :=
    exists_index_eq_of_diagonal_shift e hu hX hF hab ht ha hb hna hnb hf hg
  rw [he, hp, hq]
  simp only [supported_eq_span_single, single_mem_span_single, mem_Ici, mem_Iic]
  constructor
  · exact fun h ↦ ⟨p, le_rfl, by omega⟩
  · rintro ⟨j, h, h'⟩
    omega

/-- An eigenline missed by both tails is equivalent to negative index. -/
theorem index_neg_iff_of_diagonal_shift [FiniteDimensional K (ker D)] :
    (D).index < 0 ↔ ∃ j, single j 1 ∉ A ∧ single j 1 ∉ B := by
  obtain ⟨p, q, hp, hq, _, he⟩ :=
    exists_index_eq_of_diagonal_shift e hu hX hF hab ht ha hb hna hnb hf hg
  rw [he, hp, hq]
  simp only [supported_eq_span_single, single_mem_span_single, mem_Ici, mem_Iic]
  constructor
  · exact fun h ↦ ⟨q + 1, by omega, by omega⟩
  · rintro ⟨j, h, h'⟩
    omega

end Submodule
