/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators

/-! # Testing morphisms of sheaves of modules on a generating family -/

public section

open CategoryTheory

universe u

namespace SheafOfModules.GeneratingSections

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M N : SheafOfModules.{u} R}

/-- Maps out of a generated sheaf agree if they agree on the generators. -/
theorem hom_ext (σ : M.GeneratingSections) {f g : M ⟶ N}
    (h : ∀ i, sectionsMap f (σ.s i) = sectionsMap g (σ.s i)) : f = g := by
  apply (cancel_epi σ.π).mp
  rw [π, freeHomEquiv_symm_comp, freeHomEquiv_symm_comp, funext h]

/-- A map onto a generating family of sections is an epimorphism. -/
theorem epi_of_mem_range (σ : N.GeneratingSections) (f : M ⟶ N)
    (h : ∀ i, σ.s i ∈ Set.range (sectionsMap f)) : Epi f := by
  choose x hx using h
  have he : M.freeHomEquiv.symm x ≫ f = σ.π := by
    rw [π, freeHomEquiv_symm_comp, funext hx]
  exact epi_of_epi_fac he

end SheafOfModules.GeneratingSections
