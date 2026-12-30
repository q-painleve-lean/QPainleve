/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import TauCeti.CategoryTheory.Linear.Biproduct
public import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-! # Finiteness of morphisms from summands of sums of shifts -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {R : Type*} [CommSemiring R] [Linear R C]

/-- Finiteness of maps into a fixed target passes from all shifts of the
generators to retracts of their finite direct sums. -/
theorem finite_hom_of_triangEnvelopeIter_zero {P : ObjectProperty C} {X Y : C}
    (hX : P.triangEnvelopeIter 0 X)
    (h : ∀ A, P A → ∀ i : ℤ, Module.Finite R (A⟦i⟧ ⟶ Y)) :
    Module.Finite R (X ⟶ Y) := by
  let Q : ObjectProperty C := fun M ↦ Module.Finite R (M ⟶ Y)
  have : Q.IsStableUnderRetracts := by
    constructor
    intro M N r hN
    have : Module.Finite R (N ⟶ Y) := hN
    exact Module.Finite.of_surjective (Linear.leftComp R Y r.i)
      (fun f ↦ ⟨r.r ≫ f, by simp⟩)
  have : Q.IsClosedUnderBinaryProducts := by
    apply isClosedUnderBinaryProducts_of_prop_biprod
    intro A B hA hB
    have : Module.Finite R (A ⟶ Y) := hA
    have : Module.Finite R (B ⟶ Y) := hB
    exact inferInstanceAs (Module.Finite R (A ⊞ B ⟶ Y))
  suffices hh : P.triangEnvelopeIter 0 ≤ Q from hh _ hX
  rw [triangEnvelopeIter_zero, retractClosure_le_iff]
  apply limitsClosure_le
  rintro A ⟨B, i, e, hB⟩
  exact Q.prop_of_iso e.symm (h _ hB i)

omit [HasZeroObject C] [Pretriangulated C] in
/-- A linear shift preserves finiteness of the endomorphism space of a generator
whose endomorphisms are all scalars. -/
theorem finite_end_shift_of_surjective_algebraMap {E : C}
    (h : Function.Surjective (algebraMap R (End E))) (n : ℤ)
    [(shiftFunctor C n).Linear R] : Module.Finite R (E⟦n⟧ ⟶ E⟦n⟧) := by
  have he : Module.Finite R (End E) := Module.Finite.of_surjective
    (Algebra.linearMap R (End E)) h
  exact (Module.Finite.equiv_iff ((shiftFunctor C n).homLinearEquiv R E E)).mp
    ((Module.Finite.equiv_iff (End.linearEquiv (R := R))).mp he)

/-- Finiteness of endomorphisms in the target degree suffices for finite
coefficients, even if the shift is not linear. -/
theorem finite_hom_of_triangEnvelopeIter_zero_singleton {E Y : C}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    {n : ℤ} (hEnd : Module.Finite R (E⟦n⟧ ⟶ E⟦n⟧))
    (hY : (singleton E).triangEnvelopeIter 0 Y) :
    Module.Finite R (Y ⟶ E⟦n⟧) := by
  apply finite_hom_of_triangEnvelopeIter_zero hY
  rintro _ ⟨⟩ i
  by_cases hi : i = n
  · subst i
    exact hEnd
  have := homOrthogonal_shifts ho hi
  infer_instance

/-- Only finitely many shifts of an exceptional object can receive maps
from a summand of a finite sum of its shifts. -/
theorem finite_support_hom_shift_of_triangEnvelopeIter_zero_singleton {E Y : C}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hY : (singleton E).triangEnvelopeIter 0 Y) :
    Set.Finite {n : ℤ | Nontrivial (Y ⟶ E⟦n⟧)} := by
  let S (A : C) := {n : ℤ | Nontrivial (A ⟶ E⟦n⟧)}
  let Q : ObjectProperty C := fun M ↦ (S M).Finite
  have : Q.IsStableUnderRetracts := by
    constructor
    intro M N r hN
    refine Set.Finite.subset hN fun n hn ↦ ?_
    have : Nontrivial (M ⟶ E⟦n⟧) := hn
    exact Function.Surjective.nontrivial (f := fun g : N ⟶ E⟦n⟧ ↦ r.i ≫ g)
      (fun f ↦ ⟨r.r ≫ f, by simp⟩)
  have : Q.IsClosedUnderBinaryProducts := by
    apply isClosedUnderBinaryProducts_of_prop_biprod
    intro A B hA hB
    refine (Set.Finite.union hA hB).subset fun n hn ↦ ?_
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    have := not_nontrivial_iff_subsingleton.mp (show ¬Nontrivial (A ⟶ E⟦n⟧) from ha)
    have := not_nontrivial_iff_subsingleton.mp (show ¬Nontrivial (B ⟶ E⟦n⟧) from hb)
    apply not_nontrivial_iff_subsingleton.mpr _ hn
    exact ⟨fun f g ↦ biprod.hom_ext' f g (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  suffices hh : (singleton E).triangEnvelopeIter 0 ≤ Q from hh _ hY
  rw [triangEnvelopeIter_zero, retractClosure_le_iff]
  apply limitsClosure_le
  rintro A ⟨_, i, e, ⟨⟩⟩
  apply Q.prop_of_iso e.symm
  refine (Set.finite_singleton i).subset fun n hn ↦ ?_
  by_contra h
  exact not_nontrivial_iff_subsingleton.mpr (homOrthogonal_shifts ho (Ne.symm h)) hn

end CategoryTheory.ObjectProperty
