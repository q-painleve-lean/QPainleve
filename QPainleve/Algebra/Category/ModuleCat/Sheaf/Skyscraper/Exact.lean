/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-! # Exactness of the linear skyscraper functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.SheafOfModules

universe u

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (x : X)

local notation "Rx" => TopCat.Presheaf.stalk (C := CommRingCat) R.obj x

instance : (skyscraperFunctor R x).Additive :=
  (skyscraperFunctor R x).additive_of_preserves_binary_products

/-- An epimorphism of stalk modules induces a sectionwise surjection. -/
theorem skyscraperFunctor_map_surjective {M N : ModuleCat.{u} Rx} (f : M ⟶ N) [Epi f]
    (U : (Opens X)ᵒᵖ) :
    Function.Surjective (((skyscraperFunctor R x).map f).val.app U) := by
  let E := SheafOfModules.evaluation (ringCatSheaf R) U
  change Function.Surjective (E.map ((skyscraperFunctor R x).map f))
  rw [← ModuleCat.epi_iff_surjective,
    ← epi_comp_iff_of_isIso _ (E.map (eqToHom (skyscraperFunctor_obj R x N))),
    ← epi_comp_iff_of_epi (E.map (eqToHom (skyscraperFunctor_obj R x M).symm)),
    ← E.map_comp, ← E.map_comp, ModuleCat.epi_iff_surjective]
  intro s
  obtain ⟨t, ht⟩ := ((ModuleCat.epi_iff_surjective f).mp inferInstance).comp_left
    (α := PLift (x ∈ U.unop)) s
  refine ⟨t, ?_⟩
  funext p
  exact (skyscraperFunctor_map_val_app_apply R x f U t p).trans (congrFun ht p)

instance : (skyscraperFunctor R x).PreservesEpimorphisms where
  preserves f _ := (SheafOfModules.forget _).epi_of_epi_map
    (PresheafOfModules.epi_of_surjective fun U ↦ skyscraperFunctor_map_surjective R x f U)

instance : PreservesFiniteColimits (skyscraperFunctor R x) := by
  have := (skyscraperFunctor R x).preservesHomology_of_preservesEpis_and_kernels
  exact (skyscraperFunctor R x).preservesFiniteColimits_of_preservesHomology

end SheafOfModules
