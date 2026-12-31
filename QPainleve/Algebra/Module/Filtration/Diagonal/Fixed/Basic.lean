/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.LinearAlgebra.Quotient.Diagonal.Increasing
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

end Submodule

open Submodule

namespace QPainleve

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {F : ι → ℤ → Submodule R M} {b d : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i)) (hD : Function.Surjective (filtrationDiagonal F d))

local notation "Pos" => {i // 0 < b i}

include ha hD in
/-- A surjective diagonal yields a band reaching any prescribed positive cut
by translation, with unchanged bounds on all nonpositive rows. -/
theorem exists_surjective_simultaneous_of_filtrationDiagonal [Finite Pos] (a : Pos → ℤ) :
    ∃ (c : ι → ℤ) (n : ℕ), c ≤ d ∧
      (∀ i : Pos, c i + b i ≤ d i) ∧ (∀ i j, j ∈ Set.Ico (c i) (d i) → 0 < b i) ∧
      Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))) ∧
      ∀ i : Pos, c i + (n : ℤ) • b i = a i := by
  obtain ⟨n, hn⟩ := Int.exists_forall_sub_mul_le (l := fun i : Pos ↦ a i + b i)
    (c := fun i ↦ d i) (b := fun i ↦ (b i).natAbs)
    (fun i h ↦ False.elim (i.prop.ne' (Int.natAbs_eq_zero.mp h)))
  let c (i : ι) := if h : 0 < b i then a ⟨i, h⟩ - n * (b i).natAbs else d i
  have hd (i : Pos) : c i + b i ≤ d i := by
    simp only [c, dite_eq_left i.prop, sub_add_eq_add_sub]
    exact hn n le_rfl i
  have hcd : c ≤ d := by
    intro i
    by_cases h : 0 < b i
    · exact (le_add_of_nonneg_right h.le).trans (hd ⟨i, h⟩)
    · simp [c, h]
  have hpos (i j) (hj : j ∈ Set.Ico (c i) (d i)) : 0 < b i := by
    by_contra hi
    exact hj.2.not_ge (by simpa only [c, dite_eq_right hi] using hj.1)
  rw [filtrationDiagonal_def] at hD
  have hl := Subquotient.surjective_simultaneous_of_surjective_pi_mkQ
    (fun i ↦ F i (c i)) (fun i ↦ F i (d i)) (fun i ↦ by
      by_cases h : 0 < b i
      · exact ha i h (hcd i)
      · simp [c, h]) hD
  refine ⟨c, n, hcd, hd, hpos, hl, ?_⟩
  intro i
  simp only [c, dite_eq_left i.prop, smul_eq_mul, Int.natCast_natAbs, abs_of_pos i.prop,
    sub_add_cancel]

end QPainleve
