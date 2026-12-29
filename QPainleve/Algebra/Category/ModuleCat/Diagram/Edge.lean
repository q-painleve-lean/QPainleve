/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Saturation at an edge of a short exact sequence of diagrams -/

public section

open LinearMap

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {J R : Type*} [Category* J] [Ring R]
    {S : ShortComplex (J ⥤ ModuleCat.{u} R)} (hs : S.ShortExact)

include hs

/-- An edge on a quotient diagram is injective precisely when the
subdiagram at its source is the full inverse image of that at its target. -/
theorem injective_map_iff_range_app_eq_comap {k l : J} (a : k ⟶ l) :
    Function.Injective (S.X₃.map a).hom ↔
      range (S.f.app k).hom = (range (S.f.app l).hom).comap (S.X₂.map a).hom := by
  have he (j : J) := hs.map_of_exact ((evaluation J (ModuleCat.{u} R)).obj j)
  have hk (j : J) : ker (S.g.app j).hom = range (S.f.app j).hom :=
    LinearMap.exact_iff.mp ((moduleCat_exact_iff_function_exact _).mp (he j).exact)
  have h : Function.Surjective (S.g.app k).hom := (he k).moduleCat_surjective_g
  rw [← ker_eq_bot, ← (Submodule.comap_injective_of_surjective h).eq_iff, ← ker_comp,
    ← ModuleCat.hom_comp, ← S.g.naturality, ModuleCat.hom_comp, ker_comp, hk,
    Submodule.comap_bot, hk, eq_comm]

end CategoryTheory.ShortComplex.ShortExact
