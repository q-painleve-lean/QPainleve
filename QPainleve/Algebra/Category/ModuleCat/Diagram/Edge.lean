/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Injective edges in subdiagrams and quotients -/

public section

open LinearMap

universe u

namespace CategoryTheory.NatTrans

variable {J R : Type*} [Category* J] [Ring R] {X Y : J ⥤ ModuleCat.{u} R} (f : Y ⟶ X) [Mono f]

/-- Every component of a monomorphism of module diagrams is injective. -/
theorem injective_app (k : J) : Function.Injective (f.app k).hom :=
  (ModuleCat.mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app f).mp inferInstance k)

include f in
/-- An injective arrow of a module diagram restricts to an injective arrow of a subdiagram. -/
theorem injective_map_of_mono {k l : J} (a : k ⟶ l) (h : Function.Injective (X.map a).hom) :
    Function.Injective (Y.map a).hom := by
  apply Function.Injective.of_comp (f := (f.app l).hom)
  change Function.Injective ((f.app l).hom ∘ₗ (Y.map a).hom)
  rw [← ModuleCat.hom_comp, f.naturality, ModuleCat.hom_comp]
  exact h.comp (f.injective_app k)

end CategoryTheory.NatTrans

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
    ((he j).exact.moduleCat_range_eq_ker).symm
  have h : Function.Surjective (S.g.app k).hom := (he k).moduleCat_surjective_g
  rw [← ker_eq_bot, ← (Submodule.comap_injective_of_surjective h).eq_iff, ← ker_comp,
    ← ModuleCat.hom_comp, ← S.g.naturality, ModuleCat.hom_comp, ker_comp, hk,
    Submodule.comap_bot, hk, eq_comm]

end CategoryTheory.ShortComplex.ShortExact
