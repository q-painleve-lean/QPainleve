/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.TruncationCohomology
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-! # Testing extension-closed properties on cohomology in a finite interval -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (v : TStructure C)

/-- Lower boundedness is preserved by upper truncation. -/
theorem plus_truncLT_obj {X : C} (hX : v.plus X) (n : ℤ) :
    v.plus ((v.truncLT n).obj X) := by
  obtain ⟨a, ha⟩ := hX
  exact ⟨a, v.isGE_truncLT_obj _ a _⟩

/-- Upper boundedness is preserved by lower truncation. -/
theorem minus_truncGE_obj {X : C} (hX : v.minus X) (n : ℤ) :
    v.minus ((v.truncGE n).obj X) := by
  obtain ⟨b, hb⟩ := hX
  exact ⟨b, v.isLE_truncGE_obj _ _ b⟩

/-- The graded piece of the truncation filtration is cohomology placed in its
original degree. -/
noncomputable def truncGELTIsoShiftHomologyZero (i : ℤ) :
    v.truncGELT i (i + 1) ≅ v.homologyZero.shift i ⋙ v.heart.ι ⋙ shiftFunctor C (-i) := by
  have h (X : C) : v.IsLE ((v.truncLT (i + 1)).obj X) i := v.isLE_of_le _ (i + 1 - 1) i
  have (X : C) := v.isIso_homologyZero_shift_map_truncLTι X i (i + 1) (by lia)
  refine NatIso.ofComponents (fun X ↦
    v.truncGEIsoShiftHomologyZero ((v.truncLT (i + 1)).obj X) i ≪≫
      (v.heart.ι ⋙ shiftFunctor C (-i)).mapIso
        (asIso ((v.homologyZero.shift i).map ((v.truncLTι (i + 1)).app X)))) ?_
  intro X Y f
  change (v.truncGE i).map ((v.truncLT (i + 1)).map f) ≫ _ = _
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, v.truncGEIsoShiftHomologyZero_hom_naturality, Category.assoc,
    Category.assoc]
  congr 1
  change (v.heart.ι ⋙ shiftFunctor C (-i)).map _ ≫ _ = _
  rw [← Functor.map_comp, ← Functor.map_comp, NatTrans.naturality,
    Functor.map_comp, Functor.map_comp]
  rfl

@[simp] theorem truncGELTIsoShiftHomologyZero_hom_app (i : ℤ) (X : C) :
    letI : v.IsLE ((v.truncLT (i + 1)).obj X) i := v.isLE_of_le _ (i + 1 - 1) i
    (v.truncGELTIsoShiftHomologyZero i).hom.app X =
      (v.truncGEIsoShiftHomologyZero ((v.truncLT (i + 1)).obj X) i).hom ≫
        (((v.homologyZero.shift i).map ((v.truncLTι (i + 1)).app X)).hom)⟦-i⟧' := by
  unfold truncGELTIsoShiftHomologyZero
  rfl

variable [IsTriangulated C]

/-- An extension-closed property of a bounded object can be verified on each
cohomology object shifted to its degree. -/
theorem prop_of_bounded_of_shift_homologyZero (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] {X : C} (hX : v.bounded X)
    (h : ∀ i : ℤ, P (((v.homologyZero.shift i).obj X).obj⟦-i⟧)) : P X :=
  v.prop_of_bounded_of_truncGELT P hX fun i ↦
    P.prop_of_iso ((v.truncGELTIsoShiftHomologyZero i).symm.app X) (h i)

/-- If the property holds for the zero object, it suffices to check degrees
in any interval known to contain the cohomology. -/
theorem prop_of_shift_homologyZero_of_isGE_of_isLE (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] [P.ContainsZero]
    (X : C) (a b : ℤ) [v.IsGE X a] [v.IsLE X b]
    (h : ∀ i ∈ Set.Icc a b, P (((v.homologyZero.shift i).obj X).obj⟦-i⟧)) : P X := by
  apply v.prop_of_bounded_of_shift_homologyZero P
    ((v.mem_bounded_iff X).mpr ⟨⟨a, inferInstance⟩, ⟨b, inferInstance⟩⟩)
  intro i
  by_cases hi : i ∈ Set.Icc a b
  · exact h i hi
  apply P.prop_of_isZero
  apply (v.heart.ι ⋙ shiftFunctor C (-i)).map_isZero
  simp only [Set.mem_Icc] at hi
  rcases lt_or_ge i a with h | h
  · exact v.isZero_homologyZero_shift_obj_of_isGE X a i h
  · exact v.isZero_homologyZero_shift_obj_of_isLE X b i (by lia)

end CategoryTheory.Triangulated.TStructure

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A triangulated functor killing every cohomology object of a bounded
object kills the object itself. No t-structure on the target is needed. -/
theorem isZero_obj_of_forall_isZero_obj_homologyZero_shift (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) {X : C} (hX : v.bounded X)
    (h : ∀ i : ℤ, IsZero (F.obj ((v.homologyZero.shift i).obj X).obj)) : IsZero (F.obj X) :=
  v.prop_of_bounded_of_shift_homologyZero F.kernel hX fun i ↦
    (F.kernel.prop_shift_iff_of_isStableUnderShift _ (-i)).mpr (h i)

end CategoryTheory.Functor
