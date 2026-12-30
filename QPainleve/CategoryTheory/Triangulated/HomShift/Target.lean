/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.HomShift.Finite
public import Mathlib.CategoryTheory.Triangulated.Generators
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.LinearAlgebra.Exact

/-! # Finite graded morphisms from a fixed source -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    (R : Type*) [Semiring R] [Linear R C] (A : C)

/-- The class of targets admitting finite graded Hom from a fixed object.
The finiteness conditions are those of `finiteHomShifts`, with the source fixed. -/
def finiteHomShiftsFrom : ObjectProperty C := fun E ↦ finiteHomShifts R E A

theorem finiteHomShiftsFrom_iff (E : C) :
    finiteHomShiftsFrom R A E ↔ finiteHomShifts R E A := Iff.rfl

instance : (finiteHomShiftsFrom R A).IsStableUnderRetracts where
  of_retract {E F} r h := by
    rw [finiteHomShiftsFrom_iff, finiteHomShifts_iff] at h ⊢
    have hs (d : ℤ) : Function.Surjective (Linear.rightComp R A (r.r⟦d⟧')) :=
      fun f ↦ ⟨f ≫ r.i⟦d⟧', by simp [← Functor.map_comp]⟩
    refine ⟨h.1.subset fun d hd ↦ ?_, fun d ↦ ?_⟩
    · have : Nontrivial (A ⟶ E⟦d⟧) := hd
      exact (hs d).nontrivial
    · have := h.2 d
      exact Module.Finite.of_surjective _ (hs d)

instance : (finiteHomShiftsFrom R A).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun E h ↦ by
    change finiteHomShiftsFrom R A (E⟦a⟧)
    rw [finiteHomShiftsFrom_iff, finiteHomShifts_iff] at h ⊢
    let e (d : ℤ) := Linear.homCongr R (Iso.refl A) ((shiftFunctorAdd C a d).app E)
    refine ⟨(h.1.preimage (add_right_injective a).injOn).subset ?_, fun d ↦
      (Module.Finite.equiv_iff (e d)).mp (h.2 _)⟩
    exact fun d hd ↦ (e d).toEquiv.nontrivial_congr.mpr hd⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]

instance : (finiteHomShiftsFrom R A).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, finiteHomShifts_of_subsingleton R
    fun d ↦ ⟨((shiftFunctor C d).map_isZero (isZero_zero _)).eq_of_tgt⟩⟩

variable [Pretriangulated C] {S : Type*} [Ring S] [Linear S C] [IsNoetherianRing S]

instance : (finiteHomShiftsFrom S A).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    rw [finiteHomShiftsFrom_iff, finiteHomShifts_iff] at h₁ h₃ ⊢
    refine ⟨(h₁.1.union h₃.1).subset fun d hd ↦ ?_, fun d ↦ ?_⟩
    · by_contra h
      have : Subsingleton (A ⟶ (T⟦d⟧).obj₁) := not_nontrivial_iff_subsingleton.mp
        (fun h₁ ↦ h (Or.inl h₁))
      have : Subsingleton (A ⟶ (T⟦d⟧).obj₃) := not_nontrivial_iff_subsingleton.mp
        (fun h₃ ↦ h (Or.inr h₃))
      exact not_nontrivial_iff_subsingleton.mpr
        (TauCeti.subsingleton_of_exact
          (Triangle.exact_rightComp (Triangle.shift_distinguished _ hT d) A)) hd
    · have : Module.Finite S (A ⟶ (T⟦d⟧).obj₁) := h₁.2 d
      have : Module.Finite S (A ⟶ (T⟦d⟧).obj₃) := h₃.2 d
      have hex : Function.Exact (Linear.rightComp S A (T⟦d⟧).mor₁)
          (Linear.rightComp S A (T⟦d⟧).mor₂) :=
        Triangle.exact_rightComp (Triangle.shift_distinguished _ hT d) A
      exact hex.moduleFinite

instance : (finiteHomShiftsFrom S A).IsTriangulated where

/-- Finiteness in the target can be checked on generators of a thick subcategory. -/
theorem finiteHomShifts_of_mem_triangEnvelope (k : Type*) [Ring k] [IsNoetherianRing k]
    [Linear k C] {ι : Type*} {D : ι → C}
    {X Y : C} (h : (ofObj D).triangEnvelope Y) (hf : ∀ i, finiteHomShifts k (D i) X) :
    finiteHomShifts k Y X := by
  have H : (ofObj D).triangEnvelope ≤ finiteHomShiftsFrom k X := by
    rw [triangEnvelope_le_iff, ofObj_le_iff]
    exact hf
  exact H Y h

end CategoryTheory.ObjectProperty
