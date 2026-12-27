/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Simultaneous.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous
public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Int.Interval

/-! # Scalar extension of simultaneous interpolation along finite filtration intervals -/

public noncomputable section

open Submodule
open TensorProduct

namespace Submodule.Subquotient

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {l r : ι → ℤ}

variable [Finite ι] (ha : ∀ i, Antitone (F i)) (hl : l ≤ r) (h : HasGradeLifts F l r)
  (e : ∀ i, (F i (l i)).Subquotient (F i (r i)) ≃ₗ[R]
    ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1)))
  (S : Type*) [Ring S] [Algebra R S]

/-- Base change the simultaneous interval splitting to any algebra. The tensor
factor distributes across both finite products without a flatness assumption. -/
def intervalEquivBaseChange (ha : ∀ i, Antitone (F i)) (hl : l ≤ r) (h : HasGradeLifts F l r)
    (e : ∀ i, (F i (l i)).Subquotient (F i (r i)) ≃ₗ[R]
      ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1)))
    (S : Type*) [Ring S] [Algebra R S] :
    S ⊗[R] (⨅ i, F i (l i)).Subquotient (⨅ i, F i (r i)) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i), S ⊗[R] (F i s).Subquotient (F i (s + 1)) :=
  (LinearEquiv.baseChange R S _ _ (intervalEquiv ha hl h e)).trans
    ((piRightBaseChange R S _).trans (LinearEquiv.piCongrRight fun _ ↦ piRightBaseChange R S _))

@[simp] theorem intervalEquivBaseChange_tmul (a : S) (x) (i : ι) (s : Set.Ico (l i) (r i)) :
    intervalEquivBaseChange ha hl h e S (a ⊗ₜ[R] x) i s =
      a ⊗ₜ[R] intervalEquiv ha hl h e x i s := by
  simp [intervalEquivBaseChange]

section Recomputed

variable (hg : ∀ i, ∀ n ∈ Set.Ico (l i) (r i), Function.Injective ((F i n).subtype.lTensor S))
    (hrc : (⨅ i, F i (r i)).baseChange S = ⨅ i, (F i (r i)).baseChange S)

/-- Recomputing a simultaneous interval requires injectivity only at visible
grade numerators. The common lower intersection need not remain embedded. -/
def intervalEquivRecomputed :
    (⨅ i, (F i (l i)).baseChange S).Subquotient
        (⨅ i, (F i (r i)).baseChange S) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i),
        ((F i s).baseChange S).Subquotient ((F i (s + 1)).baseChange S) :=
  ((h.independentLifts ha hl).recomputedEquiv S (fun i ↦ ha i (hl i))
    (fun i hi ↦ hg i (l i) ⟨le_rfl, (hl i).lt_of_ne fun he ↦ hi.ne (congrArg (F i) he.symm)⟩)
    hrc).trans <|
    (intervalEquivBaseChange ha hl h e S).trans <|
      LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun s ↦
        baseChangeSubquotientEquiv (hg i s s.property)
          (Or.inl (ha i (by omega : (s : ℤ) ≤ s + 1)))

/-- On the class of a pure tensor in the recomputed window, coefficient extraction
agrees with scalar extension and the canonical base change of the grade. -/
@[simp] theorem intervalEquivRecomputed_mk_tmul (a : S) (x : ↥(⨅ i, F i (l i)))
    (i : ι) (s : Set.Ico (l i) (r i)) :
    intervalEquivRecomputed ha hl h e S hg hrc
      (Submodule.Quotient.mk
        (⟨a ⊗ₜ[R] x.val, (mem_iInf _).mpr fun j ↦
          baseChange_mono S (iInf_le (fun k ↦ F k (l k)) j)
            (tmul_mem_baseChange_of_mem a x.property)⟩ :
          ↥(⨅ i, (F i (l i)).baseChange S))) i s =
      baseChangeSubquotientEquiv (hg i s s.property)
        (Or.inl (ha i (by omega : (s : ℤ) ≤ s + 1)))
        (intervalEquivBaseChange ha hl h e S
          (a ⊗ₜ[R] Submodule.Quotient.mk x) i s) := by
  simp only [intervalEquivRecomputed, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    IndependentLifts.recomputedEquiv_mk_tmul]

end Recomputed

section Rank

variable [Fintype ι] (K : Type*) [Ring K] [StrongRankCondition K] [Algebra R K]
    [∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.Finite K (K ⊗[R] (F i s).Subquotient (F i (s + 1)))]
    [∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.Free K (K ⊗[R] (F i s).Subquotient (F i (s + 1)))]

omit [Finite ι]
include ha hl h e

/-- The rank is the sum of the individual grade ranks, which may vary with the step. -/
theorem finrank_interval_baseChange :
    Module.finrank K (K ⊗[R] (⨅ i, F i (l i)).Subquotient (⨅ i, F i (r i))) =
      ∑ i, ∑ s : Set.Ico (l i) (r i),
        Module.finrank K (K ⊗[R] (F i s).Subquotient (F i (s + 1))) := by
  rw [(intervalEquivBaseChange ha hl h e K).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ ↦ Module.finrank_pi_fintype _

/-- When ranks are constant at each label, the sum is the weighted interval length. -/
theorem finrank_interval_baseChange_of_constant
    (d : ι → ℕ) (hd : ∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.finrank K (K ⊗[R] (F i s).Subquotient (F i (s + 1))) = d i) :
    Module.finrank K (K ⊗[R] (⨅ i, F i (l i)).Subquotient (⨅ i, F i (r i))) =
      ∑ i, (r i - l i).toNat * d i := by
  rw [finrank_interval_baseChange ha hl h e K]
  simp [hd, Int.card_Ico]

end Rank

end Submodule.Subquotient
