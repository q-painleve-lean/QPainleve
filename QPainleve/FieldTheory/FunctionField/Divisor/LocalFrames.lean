/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.LocalFrames

/-!
# Regular matrices in local frames

For a generically invertible matrix integral in the specified local frames,
the determinant divisor is effective. If its degree is nonpositive then all
local Smith exponents vanish, so the inverse is integral in these frames too.
-/

public section

open Matrix TauCeti.AlgebraicGeometry

namespace TauCeti.LocalFrames

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {n : ℕ}

/-- An integral family of invertible rational matrices with determinant divisor of
nonpositive degree lies in the integral general linear group at every place. -/
theorem singularSupport_eq_empty_of_degree_nonpos (hF : IsFunctionField k F)
    (G : LocalFrames k F n) (hG : ∀ (P : Place k F) i j, (G P).val i j ∈ P.integers)
    (hd : Divisor.degree G.detDivisor ≤ 0) : G.singularSupport = ∅ := by
  have hc (P : Place k F) : G.detDivisor.coeff P = P.ord (G P).val.det := by
    rw [coeff_detDivisor, P.sum_cartanExponents_eq_ord_det]
  have he : 0 ≤ G.detDivisor := by
    refine (WeilDivisor.nonneg_iff _).mpr fun P ↦ ?_
    rw [hc, ← P.mem_integers_iff_ord_nonneg]
    let M := Matrix.of fun i j ↦ (⟨_, hG P i j⟩ : P.integers)
    have hM : (M.det : F) = (G P).val.det := RingHom.map_det P.integers.subtype M
    rw [← hM]
    exact M.det.property
  have hz := (Divisor.degree_eq_zero_iff hF he).mp (hd.antisymm (Divisor.degree_nonneg he))
  refine Finset.eq_empty_iff_forall_notMem.mpr fun P ↦ ?_
  rw [mem_singularSupport, not_not]
  apply P.cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero _ (hG P)
  rw [← hc, hz, WeilDivisor.coeff_zero]

/-- A rational isomorphism integral from the source frames to target frames of
at most the same degree is an isomorphism at every place. -/
theorem singularSupport_eq_empty_of_regular (hF : IsFunctionField k F)
    (G G' : LocalFrames k F n) (U : GL (Fin n) F)
    (hd : Divisor.degree G'.detDivisor ≤ Divisor.degree G.detDivisor)
    (hreg : ∀ (P : Place k F) i j,
      ((G' P).val * U.val * ((G P)⁻¹).val) i j ∈ P.integers) :
    (G' * ofRational hF U * G⁻¹).singularSupport = ∅ := by
  refine singularSupport_eq_empty_of_degree_nonpos hF _ ?_ ?_
  · intro P i j
    rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
      ofRational_apply]
    exact hreg P i j
  · rw [detDivisor_mul, detDivisor_mul, detDivisor_ofRational, detDivisor_inv,
      Divisor.degree_add, Divisor.degree_add, Divisor.degree_principal, Divisor.degree_neg,
      add_zero, ← sub_eq_add_neg, sub_nonpos]
    exact hd

end TauCeti.LocalFrames
