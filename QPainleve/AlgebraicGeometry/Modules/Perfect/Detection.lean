/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Functor
import TauCeti.CategoryTheory.Triangulated.Compact.Localization
import TauCeti.AlgebraicGeometry.Modules.Perfect.Compact
import TauCeti.AlgebraicGeometry.Modules.Perfect.Retract

/-! # Generating perfect complexes by detecting vanishing -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules] [CompactSpace X]
    [QuasiSeparatedSpace X] {ι : Type*} [Nonempty ι] [_root_.Small.{u} ι]

/-- A small nonempty family of perfect complexes generates the perfect complexes
if it detects vanishing in the unbounded derived category with quasi-coherent cohomology. -/
theorem triangEnvelope_eq_isPerfect_of_isZero (B : ι → DerivedCategory X.Modules)
    (hB : ∀ i, isPerfect X (B i))
    (h : ∀ K, DQCoh X K → (ofObj B).triangEnvelope.rightOrthogonal K → IsZero K) :
    (ofObj B).triangEnvelope = isPerfect X := by
  refine le_antisymm ((triangEnvelope_le_iff _).mpr ((ofObj_le_iff _ _).mpr hB)) ?_
  let F := (DQCoh X).ι
  let L : ι → (DQCoh X).FullSubcategory := fun i ↦ ⟨B i, DQCoh.of_isPerfect (hB i)⟩
  have hle : (ofObj L).triangEnvelope ≤ (ofObj B).triangEnvelope.inverseImage F := by
    rw [triangEnvelope_le_iff, ofObj_le_iff]
    exact fun i ↦ (ofObj B).le_triangEnvelope _ (ofObj_apply B i)
  intro K hK
  let A : (DQCoh X).FullSubcategory := ⟨K, DQCoh.of_isPerfect hK⟩
  have : ObjectProperty.Small.{u} (ofObj L) := by infer_instance
  have : ObjectProperty.EssentiallySmall.{u} (ofObj L) :=
    ⟨ofObj L, inferInstance, le_isoClosure _⟩
  apply hle A
  refine (isCompactForCoproducts_iff_triangEnvelope
    ((ofObj_le_iff L _).mpr (fun i ↦ isCompactForCoproducts_of_isPerfect (hB i))) ?_
    A).mp (isCompactForCoproducts_of_isPerfect hK)
  rw [← rightOrthogonal_triangEnvelope]
  ext Z
  exact ⟨fun hZ ↦ IsZero.of_full_of_faithful_of_isZero F Z
    (h _ Z.property (rightOrthogonal_triangEnvelope_obj_of_full F L hZ)),
    fun hz _ g _ ↦ hz.eq_of_tgt g 0⟩

end AlgebraicGeometry.Scheme.Modules
