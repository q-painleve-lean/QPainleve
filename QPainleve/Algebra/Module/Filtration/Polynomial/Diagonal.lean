/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Translate
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.Module.Filtration.Grade.Interval
import QPainleve.Order.Int

/-! # The polynomial lattice at arbitrary bounds from one surjective diagonal -/

public section

open scoped Pointwise
open Polynomial Module

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (F i))
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}
local notation "haPos" => (fun i (_ : 0 < b i) ↦ ha i)
local notation "hsPos" => (fun i (_ : 0 < b i) ↦ hs i)

variable (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x)
    (hb : ∀ i, b i ≠ 0) {d : ι → ℤ}
    (hD : Function.Surjective (filtrationDiagonal F d))

omit [Module R[X] M] [IsScalarTower R R[X] M] in
include ha hD in
private theorem exists_band [Finite Pos] (a : Pos → ℤ) :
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
    (fun i ↦ F i (c i)) (fun i ↦ F i (d i)) (fun i ↦ ha i (hcd i)) hD
  refine ⟨c, n, hcd, hd, hpos, hl, ?_⟩
  intro i
  simp only [c, dite_eq_left i.prop, smul_eq_mul, Int.natCast_natAbs, abs_of_pos i.prop,
    sub_add_cancel]

section

variable (ha' : ∀ i, 0 < b i → Antitone (F i))
    (hs' : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

include hz hD in
/-- For any positive bounds the quotient by `X ^ k` is determined by the
weighted jets, with the representative in each row given by restriction.
One surjective diagonal at an unrelated cut suffices. -/
theorem existsUnique_positiveStepJetEquiv_of_diagonal [Finite Pos] (a : Pos → ℤ) (k : ℕ) :
    ∃! e : QuotSMulTop (z ^ k) ↥(⨅ i : Pos, positiveStep ha' hs' i (a i)) ≃ₗ[R]
        ∀ i : Pos, (F i (a i)).Subquotient (F i (a i + k • b i)),
      ∀ x : ↥(⨅ i : Pos, positiveStep ha' hs' i (a i)), ∀ i : Pos,
        e (Quotient.mk x) i =
          Quotient.mk (⟨x.val, (mem_positiveStep ha' hs').mp ((mem_iInf _).mp x.prop i)⟩ :
            F i (a i)) := by
  have hpos : Function.Surjective (filtrationDiagonal (fun i : Pos ↦ F i) (fun i ↦ d i)) := by
    intro y
    obtain ⟨x, hx⟩ := hD (fun i ↦ if h : 0 < b i then y ⟨i, h⟩ else 0)
    exact ⟨x, funext fun i ↦ by simpa [i.prop] using congrFun hx i.val⟩
  obtain ⟨c, n, -, hd, -, hl, hk⟩ := exists_band (b := fun i : Pos ↦ b i)
    (fun i ↦ ha' i i.prop) hpos (fun i ↦ a i.val)
  obtain ⟨_, _, he, h⟩ := exists_equiv_translate_positiveStep_band
    (fun i : Pos ↦ hs' i i.prop) hz hd hl n
  have ea : a = c + (n : ℤ) • (fun i : Pos ↦ b i) :=
    funext fun i ↦ (hk ⟨i, i.prop⟩).symm
  subst a
  let P := fun i : Pos ↦ positiveStep ha' hs' i ((c + (n : ℤ) • (fun j : Pos ↦ b j)) i)
  have hr : Function.Surjective (Subquotient.restriction P (fun i ↦ z • P i)) := by
    rw [Subquotient.surjective_restriction_iff, Subquotient.surjective_simultaneous_iff_exists]
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Subquotient.surjective_simultaneous_iff_exists.mp h y
      (fun i ↦ (mem_positiveStep ha' hs').mp (hy i))
    refine ⟨x, (mem_iInf _).mpr fun i ↦ (mem_positiveStep ha' hs').mpr ((mem_iInf _).mp hx i),
      fun i ↦ ?_⟩
    unfold P
    rw [X_smul_positiveStep ha' hs' hz.2, mem_positiveStep]
    exact ha' i i.prop (he ⟨i, i.prop⟩) (hxy i)
  refine ⟨positiveStepJetEquiv ha' hs' hz hr k,
    positiveStepJetEquiv_mk ha' hs' hz hr k, ?_⟩
  intro e h'
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ y
  exact funext fun i ↦ (h' x i).trans (positiveStepJetEquiv_mk ha' hs' hz hr k x i).symm

end

variable [Finite ι] [Module.Finite R (intersectionStep F d)] [Projective R (intersectionStep F d)]
    (hf : ∀ i, 0 < b i → ∀ j < d i, Module.Finite R ((F i j).Subquotient (F i (j + 1))))
    (hp : ∀ i, 0 < b i → ∀ j < d i, Projective R ((F i j).Subquotient (F i (j + 1))))

include hz hb hD hf hp

/-- A single surjective diagonal with finite projective kernel suffices
for every positive cut. Only the positive grades below the reference cut have
to be finite projective. The opposite rows alone have to be exhaustive.
The coordinate acts injectively even after arbitrary base change. -/
theorem finitePresentation_and_flat_iInf_positiveStep_of_diagonal
    (hx : ∀ i, ¬0 < b i → ⨆ n, F i n = ⊤) (a : Pos → ℤ) :
    FinitePresentation R[X] ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      Flat R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) ∧
      (Algebra.lsmul R R ↥(⨅ i : Pos, positiveStep haPos hsPos i (a i)) z).IsPure := by
  obtain ⟨c, n, hcd, hd, hpos, hl, hk⟩ := exists_band ha hD a
  have ht (i j) (_ : c i ≤ j) (_ : j < d i) : F i (j + 1) ≤ F i j := ha i (by omega)
  have := finite_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ hf i (hpos i j hj) j hj.2)
  have := projective_intersectionStep_of_surjective ht hcd hD inferInstance
    (fun i j hj ↦ hp i (hpos i j hj) j hj.2)
  have := finitePresentation_of_projective R (intersectionStep F c)
  have hle (i : Pos) := le_add_of_nonneg_right (a := c i) i.prop.le
  have fin (i : Pos) : Module.Finite R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    finite_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ hj ↦ hf i i.prop j (hj.trans_le (hd i)))
  have proj (i : Pos) : Projective R ((F i (c i)).Subquotient (F i (c i + b i))) :=
    projective_filtrationInterval (fun _ _ _ ↦ ha i (by omega)) (hle i)
      (fun j _ hj ↦ hp i i.prop j (hj.trans_le (hd i)))
  have := finitePresentation_of_projective R
    (∀ i : Pos, (F i (c i)).Subquotient (F i (c i + b i)))
  exact finitePresentation_and_flat_iInf_positiveStep_of_translate ha hs hz hd hl hb hx a n hk

end Submodule
