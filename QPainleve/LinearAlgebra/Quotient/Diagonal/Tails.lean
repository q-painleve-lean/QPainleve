/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Support
public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.Data.Int.Interval

/-!
# Index of two opposite tails

With arbitrary additional trivial quotients the kernel counts the
overlap and the cokernel counts the uncovered positions. No order on
the two endpoints is assumed. The numerical identities use Mathlib's
`finrank` convention, with finiteness proved separately for finite coefficients.
-/

public section

open LinearMap Module Finsupp Set

namespace Submodule

variable {ι J R M V : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V]
    {P : ι → Submodule R M} {a b : ι} (hab : a ≠ b) (ht : ∀ i, i ≠ a → i ≠ b → P i = ⊤)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))

section

variable (e : M ≃ₗ[R] (J →₀ V)) {s t : Set J}
    (ha : (P a).map e.toLinearMap = supported V R s)
    (hb : (P b).map e.toLinearMap = supported V R t)

private theorem finite_equiv_finsupp_iff {W : Type*} [AddCommGroup W] [Module R W]
    [Nontrivial V] [Module.Finite R V] (f : W ≃ₗ[R] (s →₀ V)) :
    Module.Finite R W ↔ s.Finite := by
  rw [Module.Finite.equiv_iff f, Module.finite_finsupp_iff, ← Set.finite_coe_iff]
  simp only [not_subsingleton V, false_or, true_and, show Module.Finite R V from inferInstance]
  exact or_iff_right_of_imp fun _ ↦ by infer_instance

include ht ha hb

/-- For nonzero finite coefficients, finite generation of the intersection
is exactly finiteness of the overlap, ruling out a whole infinite tail. -/
theorem finite_ker_pi_mkQ_iff_of_supported [Nontrivial V] [Module.Finite R V] :
    Module.Finite R (ker D) ↔ (s ∩ t).Finite :=
  finite_equiv_finsupp_iff (kerPiMkQEquivSupported e ht ha hb)

include hab in
/-- The analogous test for finite cokernel uses the uncovered positions. -/
theorem finite_cokernel_pi_mkQ_iff_of_supported [Nontrivial V] [Module.Finite R V] :
    Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ↔ (s ∪ t)ᶜ.Finite :=
  finite_equiv_finsupp_iff (cokernelPiMkQEquivSupported e hab ht ha hb isCompl_compl)

end

variable (e : M ≃ₗ[R] (ℤ →₀ V)) {p q : ℤ}
    (hp : (P a).map e.toLinearMap = supported V R (Ici p))
    (hq : (P b).map e.toLinearMap = supported V R (Iic q))

private theorem compl_tails (p q : ℤ) : IsCompl (Ici p ∪ Iic q) (Ioo q p) := by
  have he : (Ici p ∪ Iic q)ᶜ = Ioo q p := by
    rw [compl_union, compl_Ici, compl_Iic, inter_comm, Ioi_inter_Iio]
  rw [← he]
  exact isCompl_compl

include ht hp hq

/-- Both cohomology modules are finite even when the tail spaces are not. -/
theorem finite_pi_mkQ_of_tails (hab : a ≠ b) [Module.Finite R V] :
    Module.Finite R (ker D) ∧ Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) := by
  have : Finite (Ici p ∩ Iic q : Set ℤ) := by rw [Ici_inter_Iic]; infer_instance
  exact ⟨Module.Finite.equiv (kerPiMkQEquivSupported e ht hp hq).symm,
    Module.Finite.equiv (cokernelPiMkQEquivSupported e hab ht hp hq (compl_tails p q)).symm⟩

variable [StrongRankCondition R] [Module.Free R V]

/-- The kernel counts positions in the closed interval. -/
theorem finrank_ker_pi_mkQ_of_tails :
    finrank R (ker D) = (q + 1 - p).toNat * finrank R V := by
  rw [(kerPiMkQEquivSupported e ht hp hq).finrank_eq, Ici_inter_Iic]
  simp [Module.finrank, rank_finsupp]

include hab

/-- The cokernel counts positions in the reversed open interval. -/
theorem finrank_cokernel_pi_mkQ_of_tails :
    finrank R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) =
      (p - q - 1).toNat * finrank R V := by
  rw [(cokernelPiMkQEquivSupported e hab ht hp hq (compl_tails p q)).finrank_eq]
  simp [Module.finrank, rank_finsupp]

/-- Signed length formula, including a gap between the tails. -/
theorem index_pi_mkQ_of_tails :
    (D).index = (q - p + 1) * finrank R V := by
  rw [index_eq_finrank_sub, finrank_ker_pi_mkQ_of_tails ht e hp hq,
    finrank_cokernel_pi_mkQ_of_tails hab ht e hp hq, Nat.cast_mul, Nat.cast_mul, ← sub_mul]
  congr 1
  omega

end Submodule
