/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Pullback.Unit
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
public import TauCeti.CategoryTheory.Adjunction.Restrict

/-! # The pullback adjunction on quasi-coherent complexes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] (f : X ⟶ Y)

/-- Unbounded derived pullback restricted to complexes with quasi-coherent cohomology. -/
abbrev derivedPullbackDQCoh : (DQCoh Y).FullSubcategory ⥤ (DQCoh X).FullSubcategory :=
  (DQCoh X).lift ((DQCoh Y).ι ⋙ f.derivedPullback) fun K ↦ f.derivedPullback_mem_DQCoh K.property

variable [QuasiCompact f] [QuasiSeparated f]

/-- Derived direct image on quasi-coherent complexes for a quasi-compact
quasi-separated morphism. -/
abbrev totalDirectImageDQCoh : (DQCoh X).FullSubcategory ⥤ (DQCoh Y).FullSubcategory :=
  (DQCoh Y).lift ((DQCoh X).ι ⋙ f.totalDirectImage) fun K ↦ f.totalDirectImage_mem_DQCoh K.property

/-- The unbounded derived pullback and direct image adjunction on quasi-coherent complexes. -/
def derivedPullbackDQCohAdj : f.derivedPullbackDQCoh ⊣ f.totalDirectImageDQCoh :=
  f.derivedPullbackAdj.fullSubcategory (P := DQCoh Y) (Q := DQCoh X)
    (fun K ↦ f.derivedPullback_mem_DQCoh K.property)
    (fun K ↦ f.totalDirectImage_mem_DQCoh K.property)

/-- Forgetting quasi-coherence recovers the original unit. -/
@[simp]
lemma derivedPullbackDQCohAdj_unit_app_hom (K : (DQCoh Y).FullSubcategory) :
    (f.derivedPullbackDQCohAdj.unit.app K).hom = f.derivedPullbackAdj.unit.app K.obj := by
  simp [derivedPullbackDQCohAdj]

/-- Forgetting quasi-coherence recovers the original counit. -/
@[simp]
lemma derivedPullbackDQCohAdj_counit_app_hom (K : (DQCoh X).FullSubcategory) :
    (f.derivedPullbackDQCohAdj.counit.app K).hom = f.derivedPullbackAdj.counit.app K.obj := by
  simp [derivedPullbackDQCohAdj]

/-- The unit on the quasi-coherent derived category is invertible if and only if the
ambient unit is invertible at the structure sheaf. -/
theorem isIso_derivedPullbackDQCohAdj_unit_iff :
    IsIso f.derivedPullbackDQCohAdj.unit ↔
      IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  rw [← f.DQCoh_le_isoLocus_derivedPullbackAdj_unit_iff, NatTrans.isIso_iff_isIso_app]
  simp only [← ObjectProperty.isIso_hom_iff, derivedPullbackDQCohAdj_unit_app_hom]
  exact ⟨fun h K hK ↦ (NatTrans.isoLocus_iff _ _).mpr (h ⟨K, hK⟩),
    fun h K ↦ (NatTrans.isoLocus_iff _ _).mp (h _ K.property)⟩

/-- Full faithfulness of pullback on the quasi-coherent derived category can be tested
on the structure sheaf alone. -/
theorem fullyFaithful_derivedPullbackDQCoh_iff :
    Nonempty f.derivedPullbackDQCoh.FullyFaithful ↔
      IsIso (f.derivedPullbackAdj.unit.app ((singleFunctor Y.Modules 0).obj (𝟙_ Y.Modules))) := by
  rw [← f.isIso_derivedPullbackDQCohAdj_unit_iff]
  constructor
  · rintro ⟨h⟩
    have := h.full
    have := h.faithful
    infer_instance
  · intro h
    exact ⟨f.derivedPullbackDQCohAdj.fullyFaithfulLOfIsIsoUnit⟩

end AlgebraicGeometry.Scheme.Hom
