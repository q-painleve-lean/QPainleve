/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Section
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.JointDetection
import QPainleve.AlgebraicGeometry.Modules.Restriction.DerivedUnit
import QPainleve.AlgebraicGeometry.Modules.Restriction.Section

/-! # Detecting derived objects by two direct images

Assume a line bundle admits a section whose nonvanishing locus is affine
over the base and whose zero set is contained in another relatively affine open.
If the two direct images vanish, the cone of multiplication by the section
vanishes by excision. Invertibility of this multiplication then recovers the
complex from its restriction to the first open. Affine direct image there
detects vanishing without boundedness or a finiteness hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

variable (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))

local notation "U" => (L.obj.nonvanishingLocus s)
local notation "T" => (derivedTensorRight L)

/-- Invertibility of a line bundle section on a quasi-coherent complex identifies
it with the derived direct image of its restriction to the nonvanishing locus. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.isIso_unit_app_of_isIso_derivedTensorWithSection
    [HasDerivedCategory.{w} (U).toScheme.Modules]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K)
    (hs : IsIso ((derivedTensorWithSection L s).app K)) :
    IsIso ((U).ι.derivedRestrictAdjunction.unit.app K) := by
  refine ((U).ι.isIso_derivedRestrictAdjunction_unit_app_iff
    (DQCoh.restrict _ hK)).mpr fun n ↦ ?_
  have := DQCoh.mem_iff.mp hK n
  have := (isIso_derivedTensorWithSection_app_iff L s K).mp hs n
  exact isIso_restrictAdjunction_unit_app_of_isIso_tensorWithSection _ s

/-- If the complement of the nonvanishing locus is contained in a relatively
affine open, the direct image detects invertibility of the section action. -/
theorem isIso_totalDirectImage_map_derivedTensorWithSection_iff
    {V : X.Opens} (hUV : U ⊔ V = ⊤) [IsAffineHom (V.ι ≫ f)]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsIso (f.totalDirectImage.map ((derivedTensorWithSection L s).app K)) ↔
      IsIso ((derivedTensorWithSection L s).app K) := by
  let := HasDerivedCategory.standard (U).toScheme.Modules
  let := HasDerivedCategory.standard V.toScheme.Modules
  exact f.isIso_totalDirectImage_map_iff_of_isIso_restrict hUV _
    (isIso_derivedRestrict_map_derivedTensorWithSection_app L s K le_rfl)
    (DQCoh.restrict V.ι hK) (DQCoh.restrict V.ι (hK.derivedTensorRight L))

/-- The direct images in twists zero and one jointly detect vanishing.
Only one section and a relatively affine neighborhood of its zero set are needed. -/
theorem isZero_iff_isZero_totalDirectImage_and_twist
    {V : X.Opens} (hUV : U ⊔ V = ⊤)
    [IsAffineHom ((U).ι ≫ f)] [IsAffineHom (V.ι ≫ f)]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsZero K ↔ IsZero (f.totalDirectImage.obj K) ∧ IsZero (f.totalDirectImage.obj ((T).obj K)) := by
  refine ⟨fun h ↦ ⟨f.totalDirectImage.map_isZero h,
    f.totalDirectImage.map_isZero ((T).map_isZero h)⟩, ?_⟩
  rintro ⟨h, ht⟩
  let := HasDerivedCategory.standard (U).toScheme.Modules
  have hs := (f.isIso_totalDirectImage_map_derivedTensorWithSection_iff L s hUV hK).mp
    (h.isIso ht _)
  exact (f.isZero_totalDirectImage_iff_of_isIso_derivedRestrictAdjunction_unit_app (U).ι
    (isIso_unit_app_of_isIso_derivedTensorWithSection L s hK hs)
    (DQCoh.restrict _ hK)).mp h

end AlgebraicGeometry.Scheme.Hom
