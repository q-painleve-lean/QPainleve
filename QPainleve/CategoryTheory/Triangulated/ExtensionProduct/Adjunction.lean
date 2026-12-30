/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Adjunction.IsoLocus
public import Mathlib.CategoryTheory.Triangulated.Subcategory

/-! # Decomposition by the counit inside an extension-closed class -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [R.CommShift ℤ] [R.IsTriangulated]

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
    have hi : IsIso (R.map f) :=
      (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).mp hZ.2
    exact ⟨Q.ext_of_isTriangulatedClosed₂ _ hT hQ hZ.1, P.prop_of_iso (asIso (R.map f)) hV.1⟩
  · rintro Y ⟨hQ, hY⟩
    obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle (a.counit.app Y)
    have hi := (NatTrans.isoLocus_iff _ _).mp (hu _ hY)
    have hc : IsIso (R.map (a.counit.app Y)) := IsIso.of_isIso_fac_left
      (a.right_triangle_components Y)
    exact ⟨_, Z, _, g, δ, hT, P.prop_map_obj _ hY,
      Q.ext_of_isTriangulatedClosed₃ _ hT (hL _ hY) hQ,
      (Triangle.isZero₃_iff_isIso₁ _ (R.map_distinguished _ hT)).mpr hc⟩

include a in
/-- An exact right adjoint with fully faithful left adjoint decomposes every object
into a term from the left adjoint and a term in the kernel. -/
theorem extensionProduct_essImage_kernel_eq_top [L.Full] [L.Faithful] :
    L.essImage.extensionProduct R.kernel = ⊤ := by
  have h : (⊤ : ObjectProperty C) ≤ NatTrans.isoLocus a.unit :=
    fun X _ ↦ (NatTrans.isoLocus_iff _ _).mpr inferInstance
  have : (⊤ : ObjectProperty D).IsTriangulatedClosed₂ := .mk' fun _ _ _ _ ↦ trivial
  have : (⊤ : ObjectProperty D).IsTriangulatedClosed₃ := .mk' fun _ _ _ _ ↦ trivial
  have he := a.extensionProduct_map_inf_kernel_eq (Q := ⊤) h (fun _ _ ↦ trivial)
  rw [ObjectProperty.map_top, top_inf_eq, top_inf_eq] at he
  exact he

end CategoryTheory.Adjunction
