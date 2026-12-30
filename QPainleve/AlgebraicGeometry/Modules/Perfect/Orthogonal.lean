/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Compact
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Compact
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Retract

/-! # Recovering perfect complexes from the double orthogonal of a perfect family -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]

variable [CompactSpace X] [QuasiSeparatedSpace X] {ι : Type*} [Nonempty ι] [_root_.Small.{u} ι]
    (B : ι → DerivedCategory X.Modules) (hB : ∀ i, isPerfect X (B i))

include hB in
/-- It suffices to test the double orthogonal of a perfect family against
objects with quasi-coherent cohomology. -/
theorem triangEnvelope_of_isPerfect_of_leftOrthogonal_DQCoh_inf_rightOrthogonal
    {K : DerivedCategory X.Modules} (hK : isPerfect X K)
    (h : (DQCoh X ⊓ (ofObj B).triangEnvelope.rightOrthogonal).leftOrthogonal K) :
    (ofObj B).triangEnvelope K := by
  let F := (DQCoh X).ι
  let L : ι → (DQCoh X).FullSubcategory := fun i ↦ ⟨B i, DQCoh.of_isPerfect (hB i)⟩
  let A : (DQCoh X).FullSubcategory := ⟨K, DQCoh.of_isPerfect hK⟩
  have hle : (ofObj L).triangEnvelope ≤ (ofObj B).triangEnvelope.inverseImage F := by
    rw [triangEnvelope_le_iff, ofObj_le_iff]
    exact fun i ↦ (ofObj B).le_triangEnvelope _ (ofObj_apply B i)
  apply hle A
  exact triangEnvelope_of_hom_eq_zero_of_rightOrthogonal_obj F L
    (fun i ↦ isCompactForCoproducts_of_isPerfect (hB i))
    (X := A) (isCompactForCoproducts_of_isPerfect hK)
    (fun Z g hZ ↦ h g ⟨Z.property, hZ⟩)

include hB in
/-- In the derived category of all sheaves, the perfect objects in the double
orthogonal of a small family of perfect complexes lie in its thick envelope. -/
theorem triangEnvelope_of_isPerfect_of_leftOrthogonal_rightOrthogonal
    {K : DerivedCategory X.Modules} (hK : isPerfect X K)
    (h : (ofObj B).triangEnvelope.rightOrthogonal.leftOrthogonal K) :
    (ofObj B).triangEnvelope K :=
  triangEnvelope_of_isPerfect_of_leftOrthogonal_DQCoh_inf_rightOrthogonal B hB hK
    (fun _ g hZ ↦ h g hZ.2)

include hB in
/-- The thick envelope of a family of perfect complexes is the perfect part
of its double orthogonal, calculated in the ambient derived category. -/
theorem triangEnvelope_eq_isPerfect_inf_leftOrthogonal_rightOrthogonal :
    (ofObj B).triangEnvelope =
      isPerfect X ⊓ (ofObj B).triangEnvelope.rightOrthogonal.leftOrthogonal := by
  refine le_antisymm (le_inf ?_ (ofObj B).triangEnvelope.le_leftOrthogonal_rightOrthogonal)
    (fun _ h ↦ triangEnvelope_of_isPerfect_of_leftOrthogonal_rightOrthogonal B hB h.1 h.2)
  rw [triangEnvelope_le_iff, ofObj_le_iff]
  exact hB

end AlgebraicGeometry.Scheme.Modules
