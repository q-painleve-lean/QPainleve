/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-! # An open part of a closed subscheme as a subobject -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)

/-- The locally closed subscheme cut out by `I` on `U`. -/
def openPart : Subobject X :=
  Subobject.mk ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι)

theorem openPart_def :
    I.openPart U = Subobject.mk ((I.subschemeι ⁻¹ᵁ U).ι ≫ I.subschemeι) := by rfl

instance isImmersion_openPart : IsImmersion (I.openPart U).arrow := by
  rw [openPart_def, ← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- A morphism factors through this locally closed subscheme exactly
when its image is contained in the open and it kills the ideal. -/
@[simp] theorem openPart_factors_iff (g : Y ⟶ X) :
    (I.openPart U).Factors g ↔ Set.range g ⊆ U ∧ I ≤ g.ker := by
  let V := I.subschemeι ⁻¹ᵁ U
  change (∃ h : Y ⟶ V.toScheme, h ≫ V.ι ≫ I.subschemeι = g) ↔ _
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨Set.range_subset_iff.mpr fun y ↦ ?_, ?_⟩
    · exact (h y).property
    · rw [← Category.assoc]
      exact I.ker_subschemeι.ge.trans (Hom.le_ker_comp _ _)
  rintro ⟨hu, hi⟩
  obtain ⟨l, rfl, -⟩ := (I.existsUnique_lift_iff_le_ker g).mpr hi
  have hl : Set.range l ⊆ Set.range V.ι := by
    rw [V.range_ι]
    exact Set.range_subset_iff.mpr fun y ↦ hu ⟨y, rfl⟩
  exact ⟨IsOpenImmersion.lift V.ι l hl, by rw [← Category.assoc, IsOpenImmersion.lift_fac]⟩

/-- Pulling back the locally closed subscheme pulls back both its
defining ideal and its open. -/
@[simp] theorem pullback_openPart (g : Y ⟶ X) :
    (Subobject.pullback g).obj (I.openPart U) = (I.comap g).openPart (g ⁻¹ᵁ U) := by
  have he {T : Scheme.{u}} (p : T ⟶ Y) :
      ((Subobject.pullback g).obj (I.openPart U)).Factors p ↔
        ((I.comap g).openPart (g ⁻¹ᵁ U)).Factors p := by
    rw [Limits.pullback_factors_iff, openPart_factors_iff, openPart_factors_iff,
      ← map_bot p, ← le_map_iff_comap_le, ← map_comp, map_bot,
      Set.range_subset_iff, Set.range_subset_iff]
    rfl
  exact le_antisymm (Subobject.le_of_factors ((he _).mp (Subobject.factors_self _)))
    (Subobject.le_of_factors ((he _).mpr (Subobject.factors_self _)))

end AlgebraicGeometry.Scheme.IdealSheafData
