/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # Injective arrows in subdiagrams of modules -/

public section

universe u

namespace CategoryTheory.NatTrans

/-- Injectivity descends along a natural transformation that is monic at
the source vertex. No assumption on the component at the target is needed. -/
theorem injective_map_of_mono_app {J R : Type*} [Category* J] [Ring R]
    {Y X : J ⥤ ModuleCat.{u} R} (i : Y ⟶ X) {j k : J} (a : j ⟶ k) [Mono (i.app j)]
    (h : Function.Injective (X.map a).hom) : Function.Injective (Y.map a).hom := by
  have : Mono (X.map a) := (ModuleCat.mono_iff_injective _).mpr h
  exact (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac (i.naturality a))

end CategoryTheory.NatTrans
