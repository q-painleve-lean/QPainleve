/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.CategoryTheory.Triangulated.HomExact
import TauCeti.LinearAlgebra.Exact

/-! # The thick subcategory of sources with finite graded Hom into a fixed target -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    (R : Type*) [Semiring R] [Linear R C] (E : C)

/-- Only finitely many shifts of `E` receive nonzero maps, and the module of
maps into each shift is finitely generated. -/
def finiteHomShifts : ObjectProperty C := fun A ↦
  Set.Finite {d : ℤ | Nontrivial (A ⟶ E⟦d⟧)} ∧ ∀ d : ℤ, Module.Finite R (A ⟶ E⟦d⟧)

theorem finiteHomShifts_iff (A : C) :
    finiteHomShifts R E A ↔
      Set.Finite {d : ℤ | Nontrivial (A ⟶ E⟦d⟧)} ∧ ∀ d : ℤ, Module.Finite R (A ⟶ E⟦d⟧) :=
  Iff.rfl

/-- Graded orthogonality implies finiteness with empty support. -/
theorem finiteHomShifts_of_subsingleton (R : Type*) [Semiring R] [Linear R C] {X Y : C}
    (h : ∀ d : ℤ, Subsingleton (X ⟶ Y⟦d⟧)) : finiteHomShifts R Y X := by
  exact (finiteHomShifts_iff _ _ _).mpr ⟨Set.finite_empty.subset fun d hd ↦
    (not_nontrivial_iff_subsingleton.mpr (h d) hd).elim, fun d ↦ by have := h d; infer_instance⟩

section

variable {R : Type*} [Semiring R] [Linear R C]

/-- Concentration in one degree reduces graded finiteness to that single module. -/
theorem finiteHomShifts_of_subsingleton_of_ne {X Y : C} {j : ℤ}
    (ht : ∀ d : ℤ, d ≠ j → Subsingleton (X ⟶ Y⟦d⟧))
    (hf : Module.Finite R (X ⟶ Y⟦j⟧)) : finiteHomShifts R Y X := by
  rw [finiteHomShifts_iff]
  refine ⟨(Set.finite_singleton j).subset fun d hd ↦ ?_, fun d ↦ ?_⟩
  · by_contra h
    exact not_nontrivial_iff_subsingleton.mpr (ht d h) hd
  · by_cases h : d = j
    · exact h.symm ▸ hf
    · have := ht d h
      infer_instance

/-- When all nonzero degrees vanish, finite generation in degree zero
suffices. In particular one may take `X = Y` with finite endomorphism module. -/
theorem finiteHomShifts_of_subsingleton_of_ne_zero {X Y : C}
    (ht : ∀ d : ℤ, d ≠ 0 → Subsingleton (X ⟶ Y⟦d⟧))
    (hf : Module.Finite R (X ⟶ Y)) : finiteHomShifts R Y X := by
  exact finiteHomShifts_of_subsingleton_of_ne ht ((Module.Finite.equiv_iff
    (Linear.homCongr R (Iso.refl X) ((shiftFunctorZero C ℤ).app Y))).mpr hf)

end

instance : (finiteHomShifts R E).IsStableUnderRetracts where
  of_retract {A B} r h := by
    have hs (d : ℤ) : Function.Surjective (Linear.leftComp R (E⟦d⟧) r.i) :=
      fun f ↦ ⟨r.r ≫ f, by simp⟩
    refine ⟨h.1.subset fun d hd ↦ ?_, fun d ↦ ?_⟩
    · have : Nontrivial (A ⟶ E⟦d⟧) := hd
      exact (hs d).nontrivial
    · have := h.2 d
      exact Module.Finite.of_surjective _ (hs d)

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

instance [∀ n : ℤ, (shiftFunctor C n).Linear R] :
    (finiteHomShifts R E).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun A h ↦ by
    let e (d : ℤ) : (A ⟶ E⟦d⟧) ≃ₗ[R] (A⟦a⟧ ⟶ E⟦d + a⟧) :=
      ((shiftFunctor C a).homLinearEquiv R A (E⟦d⟧)).trans
        (Linear.homCongr R (Iso.refl _) ((shiftFunctorAdd C d a).app E).symm)
    refine ⟨(h.1.image (· + a)).subset ?_, ?_⟩
    · intro d hd
      obtain ⟨b, rfl⟩ := (Equiv.addRight a).surjective d
      exact ⟨b, (e b).toEquiv.nontrivial_congr.mpr hd, rfl⟩
    · intro d
      obtain ⟨b, rfl⟩ := (Equiv.addRight a).surjective d
      exact (Module.Finite.equiv_iff (e b)).mp (h.2 b)⟩

variable [HasZeroObject C]

instance : (finiteHomShifts R E).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, finiteHomShifts_of_subsingleton R
    fun _ ↦ ⟨(isZero_zero _).eq_of_src⟩⟩

variable [Pretriangulated C] {S : Type*} [Ring S] [Linear S C] [IsNoetherianRing S]

instance : (finiteHomShifts S E).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    refine ⟨(h₁.1.union h₃.1).subset fun d hd ↦ ?_, fun d ↦ ?_⟩
    · by_contra h
      have : Subsingleton (T.obj₁ ⟶ E⟦d⟧) := not_nontrivial_iff_subsingleton.mp
        (fun h₁ ↦ h (Or.inl h₁))
      have : Subsingleton (T.obj₃ ⟶ E⟦d⟧) := not_nontrivial_iff_subsingleton.mp
        (fun h₃ ↦ h (Or.inr h₃))
      exact not_nontrivial_iff_subsingleton.mpr
        (TauCeti.subsingleton_of_exact (Triangle.exact_leftComp hT (E⟦d⟧))) hd
    · have := h₁.2 d
      have := h₃.2 d
      have hex : Function.Exact (Linear.leftComp S (E⟦d⟧) T.mor₂)
          (Linear.leftComp S (E⟦d⟧) T.mor₁) := Triangle.exact_leftComp hT _
      exact hex.moduleFinite

instance [∀ n : ℤ, (shiftFunctor C n).Linear S] : (finiteHomShifts S E).IsTriangulated where

end CategoryTheory.ObjectProperty
