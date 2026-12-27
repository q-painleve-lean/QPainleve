/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.Submodule.Pointwise

/-! # Coordinates of the image filtration of an endomorphism -/

public section

open LinearMap Submodule
open scoped Pointwise

namespace Module.End

variable {S M ι : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]
  {U : End S M} {m k : ℕ} {x : S}

/-- A scalar multiple of an automorphism has image the full scalar multiple
of the ambient module. No regularity of the scalar is needed. -/
theorem range_pow_of_eq_smul_equiv (e : M ≃ₗ[S] M) (he : U ^ m = x • e.toLinearMap) :
    range (U ^ m) = x • (⊤ : Submodule S M) := by
  rw [he]
  apply SetLike.coe_injective
  change Set.range (fun y : M ↦ x • e y) = x • (Set.univ : Set M)
  rw [Set.range_smul, Set.range_eq_univ.mpr e.surjective]

/-- A positive power acting as an automorphism times a regular scalar
forces the endomorphism itself to be injective. -/
theorem injective_of_pow_eq_smul_equiv (hm : 0 < m) (hx : IsSMulRegular M x)
    (e : M ≃ₗ[S] M) (he : U ^ m = x • e.toLinearMap) : Function.Injective U :=
  Module.End.injective_of_iterate_injective hm.ne' (by rw [he]; exact hx.comp e.injective)

/-- In a consecutive frame, membership in the k-th image means divisibility
of the first k blocks by the base parameter. -/
theorem mem_range_pow_iff_dvd_repr
    (hm : range (U ^ m) = x • (⊤ : Submodule S M))
    (B : Basis (Fin m × ι) S M) (v : ι → M)
    (hB : ∀ j i, B (j, i) = (U ^ (j : Fin m).val) (v i))
    (hk : k ≤ m) (y : M) :
    y ∈ range (U ^ k) ↔ ∀ j : Fin m, j.val < k → ∀ i, x ∣ B.repr y (j, i) := by
  classical
  have ha {a b : ℕ} (hab : a ≤ b) : range (U ^ b) ≤ range (U ^ a) :=
    (LinearMap.iterateRange U).monotone hab
  constructor
  · intro hy j hj i
    let P := Submodule.comap (B.coord (j, i)) (Ideal.span {x})
    suffices range (U ^ k) ≤ P from Ideal.mem_span_singleton.mp (this hy)
    rw [range_le_iff_comap, eq_top_iff_forall_basis_mem B]
    rintro ⟨l, t⟩
    rw [mem_comap, hB, ← mul_apply_eq_comp, ← pow_add]
    by_cases h : k + l.val < m
    · let r : Fin m := ⟨_, h⟩
      have hr : r ≠ j := Fin.ne_of_val_ne (by dsimp [r]; omega)
      change B.repr ((U ^ r.val) (v t)) (j, i) ∈ Ideal.span {x}
      rw [← hB]
      simp [hr]
    · have hp := ha (le_of_not_gt h) (mem_range_self (U ^ (k + l.val)) (v t))
      rw [hm, mem_smul_pointwise_iff_exists] at hp
      obtain ⟨z, _, hz⟩ := hp
      rw [← hz]
      change B.coord (j, i) (x • z) ∈ Ideal.span {x}
      rw [map_smul, smul_eq_mul]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  · intro h
    rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    rintro ⟨j, i⟩ _
    by_cases hj : j.val < k
    · obtain ⟨a, ha'⟩ := h j hj i
      rw [ha', mul_smul]
      apply ha hk
      rw [hm]
      exact smul_mem_pointwise_smul _ _ _ mem_top
    · apply Submodule.smul_mem
      rw [hB]
      exact ha (le_of_not_gt hj) (mem_range_self _ _)

end Module.End
