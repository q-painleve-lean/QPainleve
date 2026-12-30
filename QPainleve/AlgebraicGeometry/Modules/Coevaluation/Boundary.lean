/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Away
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.IsoLocus
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.RestrictedExtension
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint

/-! # Perfect complexes away from the boundary as decomposition triangles -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

open CategoryTheory.ObjectProperty

variable (D : Set X) (A : ObjectProperty (DerivedCategory X.Modules))

/-- Decomposition triangles specified by the outer terms and the connecting map.
The latter must be an isomorphism along D. -/
def boundaryTriangles : ObjectProperty (Triangle (DerivedCategory X.Modules)) :=
  fun U ↦ U ∈ distTriang _ ∧ isPerfect X U.obj₁ ∧ A.leftOrthogonal U.obj₁ ∧
    A U.obj₃ ∧ D ⊆ derivedIsoLocus (𝟙 X) U.mor₃

@[simp] theorem boundaryTriangles_iff (U : Triangle (DerivedCategory X.Modules)) :
    boundaryTriangles D A U ↔ U ∈ distTriang _ ∧ isPerfect X U.obj₁ ∧
      A.leftOrthogonal U.obj₁ ∧ A U.obj₃ ∧ D ⊆ derivedIsoLocus (𝟙 X) U.mor₃ := Iff.rfl

variable {A} (hA : A ≤ isPerfect X)

include hA in
/-- In a decomposition triangle the boundary condition is precisely the
support condition on the middle term. -/
theorem boundaryTriangles_iff_extensionTriangles_and_perfectAway
    (U : Triangle (DerivedCategory X.Modules)) :
    boundaryTriangles D A U ↔ A.leftOrthogonal.extensionTriangles A U ∧ perfectAway D U.obj₂ := by
  rw [boundaryTriangles_iff, extensionTriangles_iff, perfectAway_iff]
  constructor
  · rintro ⟨h, hB, h₁, h₃, hi⟩
    exact ⟨⟨h, h₁, h₃⟩, (isPerfect X).ext_of_isTriangulatedClosed₂ U h hB (hA _ h₃),
      (subset_derivedIsoLocus_mor₃_iff h D).mp hi⟩
  · rintro ⟨⟨h, h₁, h₃⟩, hK, hd⟩
    exact ⟨h, (isPerfect X).ext_of_isTriangulatedClosed₁ U h hK (hA _ h₃), h₁, h₃,
      (subset_derivedIsoLocus_mor₃_iff h D).mpr hd⟩

/-- Projection from boundary triangles to perfect complexes away from D. -/
def boundaryTrianglesMiddle :
    (boundaryTriangles D A).FullSubcategory ⥤ (perfectAway D).FullSubcategory :=
  restrictedExtensionMiddle (boundaryTriangles_iff_extensionTriangles_and_perfectAway D hA)

@[simp] theorem boundaryTrianglesMiddle_comp_ι :
    boundaryTrianglesMiddle D hA ⋙ (perfectAway D).ι =
      (boundaryTriangles D A).ι ⋙ Triangle.π₂ :=
  restrictedExtensionMiddle_comp_ι _

@[simp] theorem boundaryTrianglesMiddle_obj_obj (U : (boundaryTriangles D A).FullSubcategory) :
    ((boundaryTrianglesMiddle D hA).obj U).obj = U.obj.obj₂ :=
  restrictedExtensionMiddle_obj_obj _ U

@[simp] theorem boundaryTrianglesMiddle_map_hom
    {U V : (boundaryTriangles D A).FullSubcategory} (f : U ⟶ V) :
    ((boundaryTrianglesMiddle D hA).map f).hom =
      eqToHom (boundaryTrianglesMiddle_obj_obj D hA U) ≫ f.hom.hom₂ ≫
        eqToHom (boundaryTrianglesMiddle_obj_obj D hA V).symm :=
  restrictedExtensionMiddle_map_hom _ f

variable [A.IsStableUnderShift ℤ]

instance : (boundaryTrianglesMiddle D hA).Full :=
  (fullyFaithfulRestrictedExtensionMiddle
    (boundaryTriangles_iff_extensionTriangles_and_perfectAway D hA)
    (le_rightOrthogonal_leftOrthogonal A)).full

instance : (boundaryTrianglesMiddle D hA).Faithful :=
  (fullyFaithfulRestrictedExtensionMiddle
    (boundaryTriangles_iff_extensionTriangles_and_perfectAway D hA)
    (le_rightOrthogonal_leftOrthogonal A)).faithful

/-- Only the interior objects need to admit a projection to the given block. -/
theorem isEquivalence_boundaryTrianglesMiddle_iff :
    (boundaryTrianglesMiddle D hA).IsEquivalence ↔ perfectAway D ≤ A.ι.leftAdjointObjIsDefined := by
  rw [leftAdjointObjIsDefined_ι_eq]
  exact isEquivalence_restrictedExtensionMiddle_iff _ (le_rightOrthogonal_leftOrthogonal A)

variable (ha : perfectAway D ≤ A.ι.leftAdjointObjIsDefined)

/-- The boundary presentation of interior perfect complexes, with all triangle
morphisms and no choices of representatives of their connecting arrows. -/
def boundaryTrianglesEquivalence :
    (boundaryTriangles D A).FullSubcategory ≌ (perfectAway D).FullSubcategory :=
  have := (isEquivalence_boundaryTrianglesMiddle_iff D hA).mpr ha
  (boundaryTrianglesMiddle D hA).asEquivalence

@[simp] theorem boundaryTrianglesEquivalence_functor :
    (boundaryTrianglesEquivalence D hA ha).functor = boundaryTrianglesMiddle D hA := (rfl)

end AlgebraicGeometry.Scheme.Modules
