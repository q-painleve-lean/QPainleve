/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.IndependentLifts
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
