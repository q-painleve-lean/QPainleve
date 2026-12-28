/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Eigenvalues of a twisted commuting pair -/

public section

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T F : Module.End R M} {q : Rˣ} {c : R}

/-- An injective forward shift carries a scalar eigenvalue around its
inverse geometric progression. No surjectivity of the shift is needed. -/
theorem HasEigenvalue.mul_inv_pow_of_twisted_commute (hc : T.HasEigenvalue c)
    (hf : Function.Injective F) (h : ∀ x, F (T x) = (q : R) • T (F x)) (n : ℕ) :
    T.HasEigenvalue (c * (↑(q⁻¹ ^ n) : R)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    obtain ⟨x, hx⟩ := ih.exists_hasEigenvector
    refine hasEigenvalue_of_hasEigenvector (x := F x)
      ⟨mem_eigenspace_iff.mpr ?_, (map_ne_zero_iff F hf).mpr hx.2⟩
    apply q.isUnit.isSMulRegular M
    dsimp only
    rw [← h, hx.apply_eq_smul, map_smul, pow_succ, Units.val_mul, ← mul_smul,
      mul_comm (q : R), mul_assoc c, mul_assoc (↑(q⁻¹ ^ n) : R), Units.inv_mul, mul_one]

/-- A regular scalar eigenvalue of a twisted pair with injective shift
forces the twist to have finite order if there are finitely many
eigenvalues. This does not require the module itself to have finite rank. -/
theorem HasEigenvalue.isOfFinOrder_of_twisted_commute
    (hc : T.HasEigenvalue c) (hc₀ : IsLeftRegular c) (hs : {a | T.HasEigenvalue a}.Finite)
    (hf : Function.Injective F) (h : ∀ x, F (T x) = (q : R) • T (F x)) : IsOfFinOrder q := by
  by_contra hq
  have hi : Function.Injective (fun n : ℕ ↦ c * (↑(q⁻¹ ^ n) : R)) := by
    intro m n he
    exact (injective_pow_iff_not_isOfFinOrder.mpr (mt IsOfFinOrder.of_inv hq))
      (Units.ext (hc₀ he))
  refine Set.infinite_range_of_injective hi (hs.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact hc.mul_inv_pow_of_twisted_commute hf h n

end Module.End
