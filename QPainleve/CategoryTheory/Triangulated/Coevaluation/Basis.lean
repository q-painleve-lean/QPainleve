/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import QPainleve.CategoryTheory.Linear.Coevaluation.Basis
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import QPainleve.CategoryTheory.Linear.ScalarEndomorphism
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.Retract
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

/-!
# Coevaluation from a basis in one degree

A basis of maps to one shift of a self-orthogonal generator gives the
components of a universal arrow when the other degrees vanish. For objects
in the thick envelope this identifies the object with a finite biproduct.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {E X : C}

namespace ObjectProperty

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C] {d : ℤ}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))

include ho

/-- A basis of maps to the only contributing shift defines a universal arrow
from the object to the thick envelope of the generator. -/
theorem isLocal_triangEnvelope_biproduct_lift_basis
    {R : Type*} [CommSemiring R] [Linear R C] [(shiftFunctor C d).Linear R]
    {ι : Type*} [Finite ι] (hEnd : Function.Surjective (algebraMap R (End E)))
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (b : Module.Basis ι R (X ⟶ E⟦d⟧)) :
    isLocal (singleton E).triangEnvelope
      (biproduct.lift (fun i ↦ b i) : X ⟶ ⨁ fun _ : ι ↦ E⟦d⟧) := by
  obtain ⟨B, u, v, hT⟩ := distinguished_cocone_triangle₁
    (biproduct.lift (fun i ↦ b i) : X ⟶ ⨁ fun _ : ι ↦ E⟦d⟧)
  apply (leftOrthogonal_obj₁_iff_isLocal (singleton E).triangEnvelope hT).mp
  apply (leftOrthogonal_obj₁_iff_bijective_precomp hT E).mpr
  intro n
  by_cases hn : n = d
  · subst n
    exact Linear.bijective_leftComp_biproduct_lift_basis
      ((shiftFunctor C d).surjective_algebraMap_end hEnd) b
  have := hx n hn
  have := homOrthogonal_shifts ho (Ne.symm hn)
  have : Subsingleton ((⨁ fun _ : ι ↦ E⟦d⟧) ⟶ E⟦n⟧) :=
    ⟨fun a b ↦ biproduct.hom_ext' a b fun _ ↦ Subsingleton.elim _ _⟩
  dsimp only [Triangle.mk_obj₃, Triangle.mk_obj₂]
  exact Function.bijective_of_subsingleton' _

/-- Inside the thick envelope the universal arrow associated to any finite
basis is an isomorphism. -/
theorem isIso_biproduct_lift_basis
    {R : Type*} [CommSemiring R] [Linear R C] [(shiftFunctor C d).Linear R]
    {ι : Type*} [Finite ι] (hEnd : Function.Surjective (algebraMap R (End E)))
    (hX : (singleton E).triangEnvelope X)
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (b : Module.Basis ι R (X ⟶ E⟦d⟧)) :
    IsIso (biproduct.lift (fun i ↦ b i) : X ⟶ ⨁ fun _ : ι ↦ E⟦d⟧) := by
  have hb := isLocal_triangEnvelope_biproduct_lift_basis ho hEnd hx b
  let P := singleton E
  have : (P.triangEnvelopeIter 0).IsClosedUnderFiniteProducts := by
    rw [triangEnvelopeIter_zero]
    exact IsClosedUnderFiniteProducts.mk'
  have hE := (P.triangEnvelopeIter 0).le_shift d E
    (P.le_triangEnvelopeIter 0 E (by simp [P]))
  have hY : (singleton E).triangEnvelope (⨁ fun _ : ι ↦ E⟦d⟧) :=
    P.triangEnvelopeIter_le_triangEnvelope 0 _
      ((P.triangEnvelopeIter 0).prop_of_isLimit_fan (biproduct.isLimit _) (fun _ ↦ hE))
  exact ((singleton E).triangEnvelope.isLocal_iff_isIso _ hX hY).mp hb

/-- Inside the thick envelope, a finite free Hom module in a single
degree determines the object as a sum of shifts, including the empty sum. -/
theorem nonempty_iso_biproduct_shift_of_finrank_eq
    {k : Type*} [CommSemiring k] [StrongRankCondition k] [Linear k C]
    [(shiftFunctor C d).Linear k] [Module.Free k (X ⟶ E⟦d⟧)] {r : ℕ}
    (hEnd : Function.Surjective (algebraMap k (End E)))
    (hX : (singleton E).triangEnvelope X)
    (hx : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (hf : Module.Finite k (X ⟶ E⟦d⟧)) (hr : Module.finrank k (X ⟶ E⟦d⟧) = r) :
    Nonempty (X ≅ ⨁ fun _ : Fin r ↦ E⟦d⟧) := by
  let b := Module.finBasisOfFinrankEq k (X ⟶ E⟦d⟧) hr
  have := isIso_biproduct_lift_basis ho hEnd hX hx b
  exact ⟨asIso (biproduct.lift (fun i ↦ b i))⟩

end ObjectProperty

end CategoryTheory
