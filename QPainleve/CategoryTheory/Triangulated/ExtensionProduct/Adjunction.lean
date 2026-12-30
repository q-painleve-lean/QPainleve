/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Adjunction.IsoLocus
public import TauCeti.CategoryTheory.ObjectProperty.Shift
public import TauCeti.CategoryTheory.Triangulated.CounitResolution
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # Decomposition by the counit inside an extension-closed class -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

section

variable [L.essImage.IsStableUnderShiftBy (-1 : ℤ)]

/-- The cone of the counit is killed by the right adjoint whenever the unit
is invertible at the direct image. -/
theorem mem_kernel_counitCone {X : D} (h : IsIso (a.unit.app (R.obj X))) :
    R.kernel (a.counitCone X) :=
  a.isZero_obj_obj₃_of_isIso_map (a.exists_distTriang_toCounitCone X).choose_spec
    (IsIso.of_isIso_fac_left (a.right_triangle_components X))

/-- If the unit is invertible on values of the right adjoint and the image of
the left adjoint is stable under inverse shift, the counit decomposes every object
into an image term and a kernel term. -/
theorem extensionProduct_essImage_kernel_eq_top (hu : ∀ Y, IsIso (a.unit.app (R.obj Y))) :
    L.essImage.extensionProduct R.kernel = ⊤ := by
  apply top_unique
  intro Y _
  obtain ⟨δ, hT⟩ := a.exists_distTriang_toCounitCone Y
  exact ⟨_, _, _, _, δ, hT, L.obj_mem_essImage _, a.mem_kernel_counitCone (hu Y)⟩

end

variable [L.essImage.IsStableUnderShift ℤ]

/-- If the unit is invertible on a class `P`, the counit decomposes objects whose
direct image lies in `P` into an image term and a term killed by the right adjoint.
The decomposition takes place inside any class `Q` closed under extensions and cones
and containing the image of `P`. -/
theorem extensionProduct_map_inf_kernel_eq {P : ObjectProperty C} {Q : ObjectProperty D}
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    [Q.IsTriangulatedClosed₂] [Q.IsTriangulatedClosed₃]
    (hu : P ≤ NatTrans.isoLocus a.unit) (hL : P ≤ Q.inverseImage L) :
    (P.map L).extensionProduct (Q ⊓ R.kernel) = Q ⊓ P.inverseImage R := by
  apply le_antisymm
  · rintro Y ⟨V, Z, f, g, δ, hT, hV, hZ⟩
    have hQ := (map_le_iff _ _ _).mpr hL _ hV
    rw [a.map_eq_inverseImage_inf_isoLocus_counit hu] at hV
    have hc := (L.essImage.rightOrthogonal_obj₃_iff_isColocal hT).mp
      ((a.rightOrthogonal_essImage_iff Z).mpr hZ.2)
    have hi : IsIso (R.map f) := isIso_of_yoneda_map_bijective _ fun X ↦
      (a.comp_map_bijective_iff f X).mpr (hc _ (L.obj_mem_essImage X))
    exact ⟨Q.ext_of_isTriangulatedClosed₂ _ hT hQ hZ.1, P.prop_of_iso (asIso (R.map f)) hV.1⟩
  · rintro Y ⟨hQ, hY⟩
    obtain ⟨δ, hT⟩ := a.exists_distTriang_toCounitCone Y
    exact ⟨_, _, _, _, δ, hT, P.prop_map_obj _ hY,
      Q.ext_of_isTriangulatedClosed₃ _ hT (hL _ hY) hQ,
      a.mem_kernel_counitCone ((NatTrans.isoLocus_iff _ _).mp (hu _ hY))⟩

end CategoryTheory.Adjunction
