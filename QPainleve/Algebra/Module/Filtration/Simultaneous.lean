/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous
public import QPainleve.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Int

/-!
# Simultaneous interpolation along finite filtration intervals

While filling one interval, keep the other labels at their upper bounds.
Successive lifts suffice, even when the single-label splittings are unrelated.
-/

public noncomputable section

open Submodule

namespace Submodule.Subquotient

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M} {l r : ι → ℤ}

/-- Keeping all other labels at the upper bound, lift each single grade. -/
def HasGradeLifts (F : ι → ℤ → Submodule R M) (l r : ι → ℤ) : Prop :=
  ∀ i, ∀ s ∈ Set.Ico (l i) (r i), ∀ x ∈ F i s,
    ∃ y ∈ F i s, (∀ j, j ≠ i → y ∈ F j (r j)) ∧ x - y ∈ F i (s + 1)

theorem hasGradeLifts_iff : HasGradeLifts F l r ↔
    ∀ i, ∀ s ∈ Set.Ico (l i) (r i), ∀ x ∈ F i s,
      ∃ y ∈ F i s, (∀ j, j ≠ i → y ∈ F j (r j)) ∧ x - y ∈ F i (s + 1) := by rfl

/-- Single-grade interpolation is sufficient for independent lifts of whole intervals. -/
theorem HasGradeLifts.independentLifts (h : HasGradeLifts F l r)
    (ha : ∀ i, Antitone (F i)) (hl : l ≤ r) :
    IndependentLifts (fun i ↦ F i (l i)) (fun i ↦ F i (r i)) := by
  rw [independentLifts_iff]
  intro i
  let A := (⨅ k, F k (l k)) ⊓ ⨅ j, ⨅ _ : j ≠ i, F j (r j)
  have he (s : ℤ) (hs : s ∈ Set.Ico (l i) (r i)) :
      F i s ≤ A ⊔ F i (s + 1) := by
    intro x hx
    obtain ⟨y, hy, ho, hz⟩ := h i s hs x hx
    refine mem_sup.mpr ⟨y, ⟨(mem_iInf _).mpr fun j ↦ ?_, (mem_iInf _).mpr
      fun j ↦ (mem_iInf _).mpr (ho j)⟩, x - y, hz, by abel⟩
    by_cases hj : j = i
    · subst j
      exact ha i hs.1 hy
    · exact ha j (hl j) (ho j hj)
  have hm : MonotoneOn (fun s ↦ A ⊔ F i s) (Set.Icc (l i) (r i)) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro s _ hs ht
    change s + 1 ∈ Set.Icc (l i) (r i) at ht
    exact sup_le le_sup_left (he s ⟨hs.1, by have := ht.2; omega⟩)
  exact le_sup_right.trans (hm (Set.left_mem_Icc.mpr (hl i))
    (Set.right_mem_Icc.mpr (hl i)) (hl i))

/-- Conversely independent interpolation of the intervals lifts any single grade
without changing the other coordinates. -/
theorem IndependentLifts.hasGradeLifts
    (h : IndependentLifts (fun i ↦ F i (l i)) (fun i ↦ F i (r i)))
    (ha : ∀ i, Antitone (F i)) : HasGradeLifts F l r := by
  rw [independentLifts_iff] at h
  intro i s hs x hx
  obtain ⟨y, ⟨_, hy⟩, z, hz, he⟩ := mem_sup.mp (h i (ha i hs.1 hx))
  have hz' : x - y ∈ F i (s + 1) := by
    rw [← he, add_sub_cancel_left]
    exact ha i (by have := hs.2; omega : s + 1 ≤ r i) hz
  have hy' := (F i s).sub_mem hx (ha i (by omega : s ≤ s + 1) hz')
  rw [sub_sub_cancel] at hy'
  exact ⟨y, hy', fun j hj ↦ (mem_iInf _).mp ((mem_iInf _).mp hy j) hj, hz'⟩

/-- A common representative exists for every tuple exactly when one can lift each
grade with all the other upper bounds imposed. -/
theorem simultaneous_surjective_iff_hasGradeLifts [Finite ι] (ha : ∀ i, Antitone (F i))
    (hl : l ≤ r) :
    Function.Surjective (simultaneous (fun i ↦ F i (l i)) (fun i ↦ F i (r i))) ↔
      HasGradeLifts F l r := by
  rw [simultaneous_surjective_iff]
  exact ⟨fun h ↦ h.hasGradeLifts ha, fun h ↦ h.independentLifts ha hl⟩

variable [Finite ι] (ha : ∀ i, Antitone (F i)) (hl : l ≤ r) (h : HasGradeLifts F l r)
  (e : ∀ i, (F i (l i)).Subquotient (F i (r i)) ≃ₗ[R]
    ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1)))

/-- Combine arbitrary individual interval splittings into the simultaneous splitting. -/
def intervalEquiv (ha : ∀ i, Antitone (F i)) (hl : l ≤ r) (h : HasGradeLifts F l r)
    (e : ∀ i, (F i (l i)).Subquotient (F i (r i)) ≃ₗ[R]
      ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1))) :
    (⨅ i, F i (l i)).Subquotient (⨅ i, F i (r i)) ≃ₗ[R]
      ∀ i, ∀ s : Set.Ico (l i) (r i), (F i s).Subquotient (F i (s + 1)) :=
  (simultaneousEquiv _ _ (h.independentLifts ha hl)).trans (LinearEquiv.piCongrRight e)

@[simp] theorem intervalEquiv_mk (x : ↥(⨅ i, F i (l i))) (i : ι) :
    intervalEquiv ha hl h e (Quotient.mk x) i =
      e i (Quotient.mk (⟨x.val, (mem_iInf _).mp x.property i⟩ : F i (l i))) := by
  simp [intervalEquiv]

end Submodule.Subquotient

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

open LinearMap (ker comp_apply baseChange_tmul lTensor_tmul mem_ker lTensor_comp
  ker_baseChange_of_surjective)
local notation "L" => (⨅ i, F i (l i))
local notation "U" => (⨅ i, F i (r i))

/- A class mapping to zero vanishes at every nonempty coordinate. The lower
step at such a coordinate is itself a visible grade numerator. -/
include ha hl h e hg hrc in
private theorem ker_recomputedProjection :
    letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
    ker ((((U).baseChange S).comap ((L).baseChange S).subtype).mkQ ∘ₗ (L).toBaseChange S) =
      ker (((U).comap (L).subtype).mkQ.baseChange S) := by
  apply le_antisymm
  · intro y hy
    rw [mem_ker, comp_apply, mkQ_apply, Quotient.mk_eq_zero, mem_comap, subtype_apply,
      show ((L).toBaseChange S y).val = (L).subtype.baseChange S y from rfl, hrc] at hy
    rw [mem_ker]
    apply (intervalEquivBaseChange ha hl h e S).injective
    rw [_root_.map_zero]
    funext i s
    let u := inclusion (iInf_le (fun k ↦ F k (l k)) i)
    let N := (F i (r i)).comap (F i (l i)).subtype
    have hc : intervalEquivBaseChange ha hl h e S (((U).comap (L).subtype).mkQ.baseChange S y) i =
        piRightBaseChange R S _ (LinearEquiv.baseChange R S _ _ (e i)
          (N.mkQ.lTensor S (u.lTensor S y))) := by
      clear hy
      induction y using TensorProduct.inductionOn with
      | tmul a x =>
        funext t
        rw [baseChange_tmul, mkQ_apply, intervalEquivBaseChange_tmul, intervalEquiv_mk,
          lTensor_tmul, lTensor_tmul, LinearEquiv.baseChange_tmul, piRightBaseChange_tmul]
        rfl
      | add a b ah bh => simp only [_root_.map_add, Pi.add_apply, ah, bh]
    have hi := hg i (l i) ⟨le_rfl, (s.property.1.trans_lt s.property.2)⟩
    have hz : N.mkQ.lTensor S (u.lTensor S y) = 0 := by
      rw [← baseChangeSubquotientMap_baseChangeEquivOfInjective hi (F i (r i)),
        ← mem_ker, ker_baseChangeSubquotientMap hi (Or.inl (ha i (hl i))),
        mem_comap, subtype_apply, baseChangeEquivOfInjective_apply]
      change (F i (l i)).subtype.lTensor S (u.lTensor S y) ∈ (F i (r i)).baseChange S
      rw [← comp_apply, ← lTensor_comp, subtype_comp_inclusion]
      exact (mem_iInf _).mp hy i
    rw [hc, hz, _root_.map_zero, _root_.map_zero]
    rfl
  · rw [ker_baseChange_of_surjective S _ ((U).comap (L).subtype).mkQ_surjective, ker_mkQ,
      baseChange_le_iff_le_comap]
    intro x hx
    rw [mem_comap, restrictScalars_mem, mem_ker, comp_apply, mkQ_apply,
      Quotient.mk_eq_zero, mem_comap, subtype_apply, TensorProduct.mk_apply, coe_toBaseChange_tmul]
    exact tmul_mem_baseChange_of_mem 1 hx

private def recomputedComparison :
    letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
    ((L).baseChange S).Subquotient ((U).baseChange S) ≃ₗ[S] S ⊗[R] (L).Subquotient (U) :=
  letI : AddCommGroup (S ⊗[R] M) := TensorProduct.addCommGroup
  let f := (((U).baseChange S).comap ((L).baseChange S).subtype).mkQ ∘ₗ (L).toBaseChange S
  let g := ((U).comap (L).subtype).mkQ.baseChange S
  have hf : Function.Surjective f :=
    (((U).baseChange S).comap ((L).baseChange S).subtype).mkQ_surjective.comp
      ((L).toBaseChange_surjective S)
  have hg' : Function.Surjective g :=
    LinearMap.baseChange_surjective S ((U).comap (L).subtype).mkQ_surjective
  f.equivOfSurjectiveOfKerEq g hf hg' (ker_recomputedProjection ha hl h e S hg hrc)

/-- Recompute both intersections and each grade in the extended module. Only the visible
grade numerators must embed after tensoring. The upper endpoint comparison and the
grade coordinates detect the kernel on the common quotient, even if the tensor
of the lower intersection fails to embed. -/
def intervalEquivRecomputed :
    (⨅ i, (F i (l i)).baseChange S).Subquotient
        (⨅ i, (F i (r i)).baseChange S) ≃ₗ[S]
      ∀ i, ∀ s : Set.Ico (l i) (r i),
        ((F i s).baseChange S).Subquotient ((F i (s + 1)).baseChange S) :=
  let hlc : (⨅ i, F i (l i)).baseChange S = ⨅ i, (F i (l i)).baseChange S :=
    (h.independentLifts ha hl).baseChange_iInf (iInf_mono fun i ↦ ha i (hl i)) hrc
  ((subquotientEquivOfEq _ _ _ _ hrc hlc).symm.trans
    (recomputedComparison ha hl h e S hg hrc)).trans <|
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
  simp only [intervalEquivRecomputed, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
  rw [subquotientEquivOfEq_symm_mk]
  simp only [recomputedComparison]
  erw [LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ (a ⊗ₜ[R] x),
    baseChange_tmul, mkQ_apply]

end Recomputed

omit [Finite ι] in
include ha hl h e in
/-- When all base-changed grades are finite free, the rank is the sum of the
interval lengths weighted by their grades’ ranks. -/
theorem finrank_interval_baseChange [Fintype ι] (K : Type*) [Ring K] [StrongRankCondition K]
    [Algebra R K]
    [∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.Finite K (K ⊗[R] (F i s).Subquotient (F i (s + 1)))]
    [∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.Free K (K ⊗[R] (F i s).Subquotient (F i (s + 1)))]
    (d : ι → ℕ) (hd : ∀ i, ∀ s : Set.Ico (l i) (r i),
      Module.finrank K (K ⊗[R] (F i s).Subquotient (F i (s + 1))) = d i) :
    Module.finrank K (K ⊗[R] (⨅ i, F i (l i)).Subquotient (⨅ i, F i (r i))) =
      ∑ i, (r i - l i).toNat * d i := by
  rw [(intervalEquivBaseChange ha hl h e K).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.finrank_pi_fintype]
  simp [hd, Int.card_Ico]

end Submodule.Subquotient
