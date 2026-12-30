/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators

/-! # Orthogonality and the kernel of a right adjoint -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty
namespace CategoryTheory.Adjunction
section

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [L.essImage.IsStableUnderShiftBy (-1 : ℤ)]

include a in
/-- Suppose the right adjoint inverts a map from the image of the left adjoint.
The map is invertible exactly when its target is left orthogonal to the kernel.
It suffices to test objects in a class containing the endpoints and closed under cones. -/
theorem isIso_iff_leftOrthogonal_of_isIso_map {X : C} {Y : D} (f : L.obj X ⟶ Y)
    (h : IsIso (R.map f)) {Q : ObjectProperty D}
    [Q.IsTriangulatedClosed₃]
    (hX : Q (L.obj X)) (hY : Q Y) :
    IsIso f ↔ (Q ⊓ R.kernel).leftOrthogonal Y := by
  constructor
  · intro hf Z g hZ
    exact (a.rightOrthogonal_essImage_iff Z).mpr hZ.2 g ⟨X, ⟨asIso f⟩⟩
  · intro ho
    obtain ⟨Z, hZ, g, δ, hT⟩ := Q.distinguished_cocone_triangle f hX hY
    have hz := a.isZero_obj_obj₃_of_isIso_map hT h
    obtain ⟨s, hs : 𝟙 Y = s ≫ f⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 Y) (by
      simpa using ho g ⟨hZ, hz⟩)
    have hi := (a.comp_map_bijective_iff f X).mp
      (ObjectProperty.isColocal_of_isIso ⊤ (R.map f) X trivial)
    refine ⟨s, hi.1 ?_, hs.symm⟩
    change (f ≫ s) ≫ f = 𝟙 _ ≫ f
    rw [Category.assoc, ← hs, Category.comp_id, Category.id_comp]

/-- If the unit is invertible at the direct image, the only obstruction to
recovering the object by the counit is a map to an object of the kernel. -/
theorem isIso_counit_app_iff_leftOrthogonal {Y : D}
    (h : IsIso (a.unit.app (R.obj Y))) {Q : ObjectProperty D}
    [Q.IsTriangulatedClosed₃]
    (hX : Q (L.obj (R.obj Y))) (hY : Q Y) :
    IsIso (a.counit.app Y) ↔ (Q ⊓ R.kernel).leftOrthogonal Y :=
  a.isIso_iff_leftOrthogonal_of_isIso_map _
    (IsIso.of_isIso_fac_left (a.right_triangle_components Y)) hX hY

/-- If the unit is invertible on values of the right adjoint and the image of
the left adjoint is stable under inverse shift, that image is the left orthogonal
to the kernel. -/
theorem essImage_eq_leftOrthogonal_kernel (hu : ∀ Y, IsIso (a.unit.app (R.obj Y))) :
    L.essImage = R.kernel.leftOrthogonal := by
  apply le_antisymm
  · intro Y hY Z g hZ
    exact (a.rightOrthogonal_essImage_iff Z).mpr hZ g hY
  · intro Y hY
    have : (⊤ : ObjectProperty D).IsTriangulatedClosed₃ := .mk' fun _ _ _ _ ↦ trivial
    have he := a.isIso_counit_app_iff_leftOrthogonal (Q := ⊤) (hu Y) trivial trivial
    rw [top_inf_eq] at he
    have := he.mpr hY
    exact a.mem_essImage_of_counit_isIso Y

end

section

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [L.essImage.IsStableUnderShift ℤ]

include a in
/-- A right adjoint inverts the first map of a distinguished triangle precisely
when it kills the third object, provided the left adjoint has shift-stable image. -/
theorem isZero_obj_obj₃_iff_isIso_map {T : Triangle D} (hT : T ∈ distTriang D) :
    IsZero (R.obj T.obj₃) ↔ IsIso (R.map T.mor₁) := by
  refine ⟨fun h ↦ ?_, a.isZero_obj_obj₃_of_isIso_map hT⟩
  have hc := (L.essImage.rightOrthogonal_obj₃_iff_isColocal hT).mp
    ((a.rightOrthogonal_essImage_iff _).mpr h)
  exact isIso_of_yoneda_map_bijective _ fun X ↦
    (a.comp_map_bijective_iff T.mor₁ X).mpr (hc _ (L.obj_mem_essImage X))

end

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [R.CommShift ℤ]

include a in
/-- Test right orthogonality to the images of generators by adjunction.
Only the right adjoint needs to commute with shifts. -/
theorem rightOrthogonal_triangEnvelope_ofObj_iff
    {ι : Type*} (X : ι → C) (Y : ι → D)
    (e : ∀ i, Nonempty (L.obj (X i) ≅ Y i)) (Z : D) :
    (ofObj Y).triangEnvelope.rightOrthogonal Z ↔
      (ofObj X).triangEnvelope.rightOrthogonal (R.obj Z) := by
  rw [rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff,
    rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff]
  let u (i : ι) := Classical.choice (e i)
  let v (i : ι) (n : ℤ) :=
    (Iso.homCongr (u i).symm (Iso.refl (Z⟦n⟧))).trans
      ((a.homEquiv (X i) (Z⟦n⟧)).trans
        (Iso.homCongr (Iso.refl _) ((R.commShiftIso n).app Z)))
  constructor
  · rintro h _ ⟨i⟩ n g
    apply (v i n).symm.injective
    exact (h _ (ofObj_apply Y i) n _).trans (h _ (ofObj_apply Y i) n _).symm
  · rintro h _ ⟨i⟩ n g
    apply (v i n).injective
    exact (h _ (ofObj_apply X i) n _).trans (h _ (ofObj_apply X i) n _).symm

end CategoryTheory.Adjunction
