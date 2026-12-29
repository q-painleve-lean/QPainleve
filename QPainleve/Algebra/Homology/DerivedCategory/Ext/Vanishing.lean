/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Heart

/-! # Vanishing of shifted maps between single objects -/

public section

open CategoryTheory DerivedCategory

universe u v w w'

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w'} C]
  (M N : C)

/-- A negative shift between objects concentrated in degree zero admits only
the zero map. -/
theorem subsingleton_hom_singleFunctor_shift_of_neg {i : ℤ} (hi : i < 0) :
    Subsingleton ((singleFunctor C 0).obj M ⟶ ((singleFunctor C 0).obj N)⟦i⟧) := by
  rw [← ιHeart_eq_singleFunctor]
  exact (subsingleton_iff_forall_eq 0).mpr fun f ↦
    TStructure.t.eq_zero_of_hom_ιHeart_obj_shift_neg f hi

/-- To prove vanishing in an integer shift, only a natural degree mapping to
that shift needs to be considered. -/
theorem subsingleton_hom_singleFunctor_shift_iff [HasExt.{w} C] (i : ℤ) :
    Subsingleton ((singleFunctor C 0).obj M ⟶ ((singleFunctor C 0).obj N)⟦i⟧) ↔
      ∀ n : ℕ, (n : ℤ) = i → Subsingleton (Ext.{w} M N n) := by
  constructor
  · rintro h n rfl
    exact (Ext.homEquiv.{w', w}).subsingleton_congr.mpr h
  · intro h
    obtain hi | hi := lt_or_ge i 0
    · exact subsingleton_hom_singleFunctor_shift_of_neg M N hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (Ext.homEquiv.{w', w}).subsingleton_congr.mp (h n rfl)

end CategoryTheory.Abelian
