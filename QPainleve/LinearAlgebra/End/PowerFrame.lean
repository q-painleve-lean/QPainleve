/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.RingTheory.Congruence.Subtractive
import TauCeti.RingTheory.Ideal.Operations

/-! # Coordinates of the image filtration of an endomorphism -/

public section

open LinearMap Submodule
open scoped Pointwise

namespace Module.End

variable {S M ι : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M]
  {U : End S M} {m k : ℕ} {x : S}

/-- A scalar multiple of a surjective endomorphism has image the full scalar multiple
of the ambient module. No regularity of the scalar is needed. -/
theorem range_pow_of_eq_smul_of_surjective (f : End S M) (hf : Function.Surjective f)
    (he : U ^ m = x • f) :
    range (U ^ m) = x • (⊤ : Submodule S M) := by
  rw [he]
  apply SetLike.coe_injective
  change Set.range (fun y : M ↦ x • f y) = x • (Set.univ : Set M)
  rw [Set.range_smul, Set.range_eq_univ.mpr hf]

/-- A positive power acting as an injection times a regular scalar
forces the endomorphism itself to be injective. -/
theorem injective_of_pow_eq_smul_of_injective (hm : 0 < m) (hx : IsSMulRegular M x)
    (f : End S M) (hf : Function.Injective f) (he : U ^ m = x • f) : Function.Injective U :=
  Module.End.injective_of_iterate_injective hm.ne' (by rw [he]; exact hx.comp hf)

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
      rw [hm, ← Submodule.ideal_span_singleton_smul] at hp
      exact (B.coord (j, i)).apply_mem_of_mem_smul_top hp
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

/-- In a consecutive frame the image of a vector belongs to the scalar multiple
of the module exactly when its coordinates before the last block are divisible by
the scalar. Subtractivity allows cancellation modulo the scalar over semirings. -/
theorem apply_mem_smul_iff_last_block (hx : (Ideal.span {x}).IsSubtractive)
    (hm : range (U ^ (m + 1)) = x • (⊤ : Submodule S M))
    (B : Basis (Fin (m + 1) × ι) S M) (v : ι → M)
    (hB : ∀ j i, B (j, i) = (U ^ (j : Fin (m + 1)).val) (v i)) (y : M) :
    U y ∈ x • (⊤ : Submodule S M) ↔
      ∀ j : Fin (m + 1), j ≠ Fin.last m → ∀ i, x ∣ B.repr y (j, i) := by
  classical
  let q := (Ideal.span {x}).toRingCon.mk'
  have hq (a : S) : x ∣ a ↔ q a = 0 := by
    rw [RingCon.mk'_eq_zero_iff, ← RingCon.mem_zeroIdeal, hx.zeroIdeal_toRingCon,
      Ideal.mem_span_singleton]
  -- Modulo x the last block dies and every other block moves one step forward.
  have shift (j : Fin m) (i : ι) :
      q (B.repr (U y) (j.succ, i)) =
        q (B.repr y (j.castSucc, i)) := by
    let c := q.toSemilinearMap
    suffices (c.comp (B.coord (j.succ, i))).comp U = c.comp (B.coord (j.castSucc, i)) from
      LinearMap.congr_fun this y
    apply B.ext
    rintro ⟨k, a⟩
    change q (B.repr (U (B (k, a))) (j.succ, i)) =
      q (B.repr (B (k, a)) (j.castSucc, i))
    cases k using Fin.lastCases with
    | last =>
      have hy : U (B (Fin.last m, a)) ∈ x • (⊤ : Submodule S M) := by
        rw [← hm, hB, Fin.val_last, ← mul_apply_eq_comp, ← pow_succ']
        exact mem_range_self _ _
      obtain ⟨z, _, hz⟩ := hy
      rw [← hz]
      simp [(hq x).mp dvd_rfl]
    | cast k =>
      rw [show U (B (k.castSucc, a)) = B (k.succ, a) by
        rw [hB, hB, Fin.val_succ, Fin.val_castSucc, pow_succ']; rfl]
      simp [Finsupp.single_apply]
  constructor
  · intro hy j hj i
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [hq, ← shift, ← hq]
    rw [← hm, Module.End.mem_range_pow_iff_dvd_repr hm B v hB le_rfl] at hy
    exact hy k.succ k.succ.isLt i
  intro h
  have hr : range (U ^ (m + 1)) = (range (U ^ m)).map U :=
    LinearMap.iterateRange_succ
  rw [← hm, hr]
  apply Submodule.mem_map_of_mem
  rw [Module.End.mem_range_pow_iff_dvd_repr hm B v hB (Nat.le_succ m)]
  exact fun j hj i ↦ h j (Fin.lt_last_iff_ne_last.mp hj) i

end Module.End
