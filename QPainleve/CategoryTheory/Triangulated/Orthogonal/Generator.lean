/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
import TauCeti.CategoryTheory.ObjectProperty.Retract
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators

/-! # Testing the left orthogonal and coevaluation on the shifts of a generator -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Vanishing of nonzero self-extensions makes the shifts pairwise orthogonal. -/
theorem homOrthogonal_shifts {E : C}
    (h : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧)) :
    HomOrthogonal (fun n : ℤ ↦ E⟦n⟧) := by
  intro i j hij
  suffices ∀ f : E⟦i⟧ ⟶ E⟦j⟧, f = 0 from
    ⟨fun f g ↦ (this f).trans (this g).symm⟩
  apply (forall_shift_hom_eq_zero_iff E (E⟦j⟧) (add_neg_cancel i)).mpr
  let e := (shiftFunctorAdd C j (-i)).app E
  have := h (j + -i) (by lia)
  intro f
  exact (e.homToEquiv (Z := E)).symm.injective (Subsingleton.elim _ _)

variable [HasZeroObject C] [Pretriangulated C]

/-- Vanishing of all shifted maps from objects in `P` propagates to its thick closure. -/
theorem ObjectProperty.subsingleton_hom_shift_of_mem_triangEnvelope
    {P : ObjectProperty C} {A B : C} (ha : P.triangEnvelope A)
    (hv : ∀ X, P X → ∀ n : ℤ, Subsingleton (X ⟶ B⟦n⟧)) (n : ℤ) :
    Subsingleton (A ⟶ B⟦n⟧) := by
  have ho : P.triangEnvelope.rightOrthogonal B := by
    rw [rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff]
    intro X hx j f
    exact (hv X hx j).elim f 0
  have hs : (P.triangEnvelope.shiftClosure ℤ).rightOrthogonal B := by
    rwa [shiftClosure_eq_self]
  have hz := (rightOrthogonal_shiftClosure_iff _ _).mp hs A ha n
  exact ⟨fun f g ↦ (hz f).trans (hz g).symm⟩

/-- Passing from shifts to their thick closure leaves the left orthogonal unchanged. -/
theorem ObjectProperty.leftOrthogonal_triangEnvelope (P : ObjectProperty C) :
    P.triangEnvelope.leftOrthogonal = (P.shiftClosure ℤ).leftOrthogonal := by
  apply le_antisymm
  · apply antitone_leftOrthogonal
    rw [shiftClosure_le_iff]
    exact P.le_triangEnvelope
  · rw [le_leftOrthogonal_iff_le_rightOrthogonal, triangEnvelope_le_iff]
    exact (P.le_shiftClosure (A := ℤ)).trans (le_rightOrthogonal_leftOrthogonal _)

/-- Test the left orthogonal of a thick envelope on its original generators. -/
theorem ObjectProperty.leftOrthogonal_triangEnvelope_iff (P : ObjectProperty C) (X : C) :
    P.triangEnvelope.leftOrthogonal X ↔
      ∀ Y, P Y → ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧) := by
  rw [leftOrthogonal_triangEnvelope]
  constructor
  · intro h Y hY n
    exact ⟨fun f g ↦ (h f ⟨Y, n, Iso.refl _, hY⟩).trans (h g ⟨Y, n, Iso.refl _, hY⟩).symm⟩
  · rintro h Z f ⟨Y, n, e, hY⟩
    rw [← cancel_mono e.hom, zero_comp]
    exact (h Y hY n).elim _ _

/-- A nonzero object orthogonal to all shifts of the generators cannot belong
to their thick closure. -/
theorem ObjectProperty.not_triangEnvelope_of_subsingleton_hom (P : ObjectProperty C) {X : C}
    (hx : ¬ IsZero X) (h : ∀ Y, P Y → ∀ n : ℤ, Subsingleton (X ⟶ Y⟦n⟧)) :
    ¬ P.triangEnvelope X := by
  intro hX
  exact hx ((IsZero.iff_id_eq_zero _).mpr ((P.leftOrthogonal_triangEnvelope_iff X).mpr h (𝟙 X) hX))

/-- Graded Hom vanishing against a generator gives left orthogonality to its envelope. -/
theorem ObjectProperty.leftOrthogonal_of_subsingleton {X F : C}
    (hv : ∀ d : ℤ, Subsingleton (X ⟶ F⟦d⟧)) :
    (singleton F).triangEnvelope.leftOrthogonal X := by
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
  exact fun d a ↦ (hv d).elim a 0

/-- Orthogonality in every degree extends to both thick envelopes. -/
theorem ObjectProperty.triangEnvelope_le_leftOrthogonal_of_subsingleton {E F : C}
    (hv : ∀ d : ℤ, Subsingleton (E ⟶ F⟦d⟧)) :
    (singleton E).triangEnvelope ≤ (singleton F).triangEnvelope.leftOrthogonal := by
  rw [triangEnvelope_le_iff, singleton_le_iff]
  exact leftOrthogonal_of_subsingleton hv

/-- Test the coevaluation map of a distinguished triangle just on the shifts of E. -/
theorem ObjectProperty.leftOrthogonal_obj₁_iff_bijective_precomp {T : Triangle C}
    (hT : T ∈ distTriang _) (E : C) :
    (singleton E).triangEnvelope.leftOrthogonal T.obj₁ ↔
      ∀ n : ℤ, Function.Bijective (fun g : T.obj₃ ⟶ E⟦n⟧ ↦ T.mor₂ ≫ g) := by
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_obj₁_iff_isLocal _ hT]
  refine ⟨fun h n ↦ h _ ⟨E, n, Iso.refl _, by simp⟩, ?_⟩
  rintro h Y ⟨_, n, e, ⟨⟩⟩
  have a := (e.homToEquiv (Z := T.obj₃)).bijective
  have b := (e.homToEquiv (Z := T.obj₂)).bijective
  rw [← Function.Bijective.of_comp_iff' b]
  simpa [Function.comp_def] using (h n).comp a

end CategoryTheory
