/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Unit.Basic
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Testing derived global sections by maps from the structure sheaf -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

variable (K : DerivedCategory X.Modules) (n : ℤ)

local notation "E" => (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (𝟙_ X.Modules))
local notation "F" => derivedGlobalSections R X

theorem isZero_homology_derivedGlobalSections_iff :
    IsZero ((homologyFunctor _ n).obj ((F).obj K)) ↔ Subsingleton (E ⟶ K⟦n⟧) :=
  ModuleCat.isZero_iff_subsingleton.trans
    (unitHomShiftLinearEquivHomologyDerivedGlobalSections R K n).toEquiv.subsingleton_congr.symm

theorem isZero_derivedGlobalSections_iff :
    IsZero ((F).obj K) ↔ ∀ i : ℤ, Subsingleton (E ⟶ K⟦i⟧) := by
  simp only [isZero_iff_forall_isZero_homologyFunctor_obj,
    isZero_homology_derivedGlobalSections_iff]

theorem isGE_derivedGlobalSections_iff :
    ((F).obj K).IsGE n ↔ ∀ i < n, Subsingleton (E ⟶ K⟦i⟧) := by
  simp only [isGE_iff, isZero_homology_derivedGlobalSections_iff]

theorem isLE_derivedGlobalSections_iff :
    ((F).obj K).IsLE n ↔ ∀ i > n, Subsingleton (E ⟶ K⟦i⟧) := by
  simp only [isLE_iff, isZero_homology_derivedGlobalSections_iff]

variable {K} {L : DerivedCategory X.Modules} (f : K ⟶ L)

theorem isIso_homology_derivedGlobalSections_map_iff :
    IsIso ((homologyFunctor _ n).map ((F).map f)) ↔
      Function.Bijective (fun a : E ⟶ K⟦n⟧ ↦ a ≫ f⟦n⟧') := by
  rw [ConcreteCategory.isIso_iff_bijective,
    ← (unitHomShiftLinearEquivHomologyDerivedGlobalSections R K n).toEquiv.bijective_comp,
    ← Equiv.comp_bijective _ (unitHomShiftLinearEquivHomologyDerivedGlobalSections R L n).toEquiv]
  simp only [Function.comp_def, LinearEquiv.coe_toEquiv,
    unitHomShiftLinearEquivHomologyDerivedGlobalSections_naturality]

theorem isIso_derivedGlobalSections_map_iff :
    IsIso ((F).map f) ↔
      ∀ i : ℤ, Function.Bijective (fun a : E ⟶ K⟦i⟧ ↦ a ≫ f⟦i⟧') := by
  rw [DerivedCategory.isIso_iff]
  simp only [isIso_homology_derivedGlobalSections_map_iff]

end AlgebraicGeometry.Scheme.Modules
