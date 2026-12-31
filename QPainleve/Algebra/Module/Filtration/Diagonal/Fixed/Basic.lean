/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Increasing
import QPainleve.LinearAlgebra.Quotient.Diagonal.Pair.Basic
import QPainleve.Order.Int

/-!
# Lifting on weighted bands with fixed rows

A weight zero retains the whole corresponding quotient condition. When the
moving rows are exhaustive, lifting on the fixed rows is the only obstruction
to simultaneous lifting on a sufficiently large band.
-/

public section

namespace Submodule

open LinearMap Function

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Finite ι]
    {F : ι → ℤ → Submodule R M} (ha : ∀ i, Antitone (F i))
    {l c : ι → ℤ} {b : ι → ℕ} (h : ∀ i, b i = 0 → l i ≤ c i)
    (hex : ∀ i, b i ≠ 0 → ⨆ j, F i j = ⊤)
    [hq : Module.Finite R ((∀ i, M ⧸ F i (c i)) ⧸ LinearMap.range (filtrationDiagonal F c))]

include ha h hex

/-- The reference cut with finite cokernel need only be tighter on
the rows of width zero. These rows need not be exhaustive. -/
theorem exists_surjective_filtrationDiagonal_weighted_iff :
    (∃ k : ℕ, (fun i ↦ l i - (k : ℤ) * b i) ≤ c ∧
      Surjective (filtrationDiagonal F (fun i ↦ l i - (k : ℤ) * b i))) ↔
      Surjective (LinearMap.pi fun i ↦ (if b i = 0 then F i (l i) else ⊤).mkQ) := by
  let P (k : ℕ) (i : ι) := F i (l i - (k : ℤ) * b i)
  have hm : Monotone P := by
    simpa only [P, nsmul_eq_mul, mul_neg, sub_eq_add_neg] using
      monotone_steps_add_nsmul ha (b := fun i ↦ -(b i : ℤ)) (by intro i; simp) l
  obtain ⟨n, hn⟩ := Int.exists_forall_sub_mul_le h
  have hl : (fun i ↦ F i (c i)) ≤ P n := fun i ↦ ha i (hn n le_rfl i)
  have he (i) : (⨆ k, P k i) = if b i = 0 then F i (l i) else ⊤ := by
    split
    · simp [P, ‹b i = 0›]
    · have hb : -(b i : ℤ) < 0 := by omega
      simpa [P, intersectionStep_def, nsmul_eq_mul, mul_neg, sub_eq_add_neg, hex i ‹b i ≠ 0›]
        using iSup_intersectionStep_add_nsmul (F := fun _ : Unit ↦ F i)
          (b := fun _ ↦ -(b i : ℤ)) (fun _ ↦ ha i) (fun _ ↦ hb) (fun _ ↦ l i)
  have hf := hq
  rw [filtrationDiagonal_def] at hf
  simp only [filtrationDiagonal_def]
  have hi := (exists_surjective_pi_mkQ_iff_iSup (hfin := hf) hm hl).trans (iff_of_eq
    (congrArg (fun Q : ι → Submodule R M ↦ Surjective (LinearMap.pi fun i ↦ (Q i).mkQ))
      (funext he)))
  constructor
  · rintro ⟨k, _, hk⟩
    exact hi.mp ⟨max n k, le_max_left n k, Subquotient.surjective_pi_mkQ_of_le _ _
      (hm (le_max_right n k)) hk⟩
  · intro hs
    obtain ⟨k, hk, hs'⟩ := hi.mpr hs
    exact ⟨k, hn k hk, hs'⟩

/-- With exactly two fixed rows the sole test is their sum, independently
of how high their two cuts are. -/
theorem exists_surjective_filtrationDiagonal_weighted_iff_of_pair
    {u v : ι} (huv : u ≠ v) (hu : b u = 0) (hv : b v = 0)
    (hb : ∀ i, i ≠ u → i ≠ v → b i ≠ 0) :
    (∃ k : ℕ, (fun i ↦ l i - (k : ℤ) * b i) ≤ c ∧
      Surjective (filtrationDiagonal F (fun i ↦ l i - (k : ℤ) * b i))) ↔
      F u (l u) ⊔ F v (l v) = ⊤ := by
  rw [exists_surjective_filtrationDiagonal_weighted_iff ha h hex,
    surjective_pi_mkQ_iff_of_pair _ huv (fun i hi hj ↦ ite_eq_right (hb i hi hj)),
    ite_eq_left hu, ite_eq_left hv]

end Submodule
