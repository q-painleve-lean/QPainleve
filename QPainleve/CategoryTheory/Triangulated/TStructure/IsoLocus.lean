/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.IsoLocus
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Restriction to the isomorphism locus of a comparison map

An edge of a diagram may be required to become invertible after applying an
exact localization. More generally, a comparison between two t-exact functors
commutes with both truncations. Its isomorphism locus therefore inherits the
t-structure when the comparison is compatible with shifts.
-/

public section

open CategoryTheory Limits Triangulated

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G) (t : TStructure C) (u : TStructure D) [F.TExact t u] [G.TExact t u]

/-- Naturality of the upper truncation comparison in the t-exact functor. -/
@[reassoc]
theorem truncLECompIso_hom_naturality (n : ℤ) (X : C) :
    τ.app ((t.truncLE n).obj X) ≫ (G.truncLECompIso t u n).hom.app X =
      (F.truncLECompIso t u n).hom.app X ≫ (u.truncLE n).map (τ.app X) := by
  have := F.isLE_obj t u ((t.truncLE n).obj X) n
  apply u.to_truncLE_obj_ext
  simp

/-- Naturality of the lower truncation comparison in the t-exact functor. -/
@[reassoc]
theorem truncGECompIso_hom_naturality (n : ℤ) (X : C) :
    τ.app ((t.truncGE n).obj X) ≫ (G.truncGECompIso t u n).hom.app X =
      (F.truncGECompIso t u n).hom.app X ≫ (u.truncGE n).map (τ.app X) := by
  rw [← cancel_epi ((F.truncGECompIso t u n).inv.app X)]
  have : u.IsGE ((G ⋙ u.truncGE n).obj X) n := by dsimp; infer_instance
  apply u.from_truncGE_obj_ext
  rw [← F.map_truncGEπ_app_truncGECompIso_hom_app t u n X, Category.assoc,
    Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
    τ.naturality_assoc]
  simp

include u

/-- Upper truncation preserves the isomorphism condition on the comparison. -/
theorem isIso_app_truncLE (n : ℤ) (X : C) [IsIso (τ.app X)] :
    IsIso (τ.app ((t.truncLE n).obj X)) := by
  rw [← isIso_comp_right_iff _ ((G.truncLECompIso t u n).hom.app X),
    τ.truncLECompIso_hom_naturality t u]
  infer_instance

/-- Lower truncation preserves the isomorphism condition on the comparison. -/
theorem isIso_app_truncGE (n : ℤ) (X : C) [IsIso (τ.app X)] :
    IsIso (τ.app ((t.truncGE n).obj X)) := by
  rw [← isIso_comp_right_iff _ ((G.truncGECompIso t u n).hom.app X),
    τ.truncGECompIso_hom_naturality t u]
  infer_instance

/-- A comparison compatible with shifts cuts out a triangulated subcategory
with the induced t-structure. -/
theorem hasInducedTStructure_isoLocus [τ.CommShift ℤ] :
    τ.isoLocus.HasInducedTStructure t :=
  .mk' fun X hX n ↦ by
    have := (τ.isoLocus_iff X).mp hX
    exact ⟨(τ.isoLocus_iff _).mpr (τ.isIso_app_truncLE t u n X),
      (τ.isoLocus_iff _).mpr (τ.isIso_app_truncGE t u n X)⟩

end CategoryTheory.NatTrans
