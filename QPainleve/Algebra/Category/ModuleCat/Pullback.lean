/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Pullbacks of modules along monomorphisms -/

public section

open CategoryTheory CategoryTheory.Limits LinearMap

universe u

namespace CategoryTheory.CommSq

/-- A commutative square of modules with monic vertical maps is a pullback
precisely when the left range is the inverse image of the right range. -/
theorem isPullback_iff_range_eq_comap {R : Type*} [Ring R] {A B C D : ModuleCat.{u} R}
    {f : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {g : C ⟶ D} (sq : CommSq f l r g)
    [Mono l] [Mono r] :
    IsPullback f l r g ↔ range l.hom = (range r.hom).comap g.hom := by
  constructor
  · intro h
    exact SetLike.coe_injective (Types.range_snd_of_isPullback (h.map (forget (ModuleCat R))))
  · intro h
    apply IsPullback.of_map (forget (ModuleCat R)) sq.w
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · exact (CommSq.map (forget (ModuleCat R)) sq).w
    · exact fun _ _ hxy ↦ (ModuleCat.mono_iff_injective l).mp inferInstance hxy.2
    · intro y x hy
      have hx : x ∈ range l.hom := h.ge (show g.hom x ∈ range r.hom
        from ⟨y, hy⟩)
      obtain ⟨z, rfl⟩ := hx
      refine ⟨z, (ModuleCat.mono_iff_injective r).mp inferInstance ?_, rfl⟩
      exact (ConcreteCategory.congr_hom sq.w z).trans hy.symm

end CategoryTheory.CommSq
