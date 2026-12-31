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

/-- Each mapped generator corresponds to the image of its map from the unit,
precomposed with the chosen unit isomorphism. -/
theorem map_s_apply {D : Type*} [Category* D] {K : GrothendieckTopology D}
    {S : Sheaf K RingCat.{u}} [HasSheafify K AddCommGrpCat.{u}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{u}] (σ : M.GeneratingSections)
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [Limits.PreservesColimitsOfSize.{u, u} F] (η : unit S ≅ F.obj (unit R)) (i : σ.I) :
    (σ.map F η).s i =
      unitHomEquiv (F.obj M) (η.hom ≫ F.map ((unitHomEquiv M).symm (σ.s i))) := by
  apply (unitHomEquiv _).symm_apply_eq.mp
  change (unitHomEquiv _).symm (freeHomEquiv _ (σ.mapFreeHom F η) i) = _
  rw [unitHomEquiv_symm_freeHomEquiv_apply, mapFreeHom, ιFree_mapFreeIso_hom_assoc,
    ← F.map_comp]
  refine congrArg (fun f ↦ η.hom ≫ F.map f) ?_
  exact (unitHomEquiv_symm_freeHomEquiv_apply σ.π i).symm.trans
    (congrArg (fun s ↦ (unitHomEquiv M).symm (s i))
      ((freeHomEquiv M).apply_symm_apply σ.s))

end SheafOfModules.GeneratingSections
