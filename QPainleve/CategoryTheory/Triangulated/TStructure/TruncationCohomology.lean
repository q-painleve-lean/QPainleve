/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift
import TauCeti.CategoryTheory.Shift.CommShift.Basic

/-!
# Cohomology and truncation

For any t-structure, truncation preserves cohomology in the retained degrees.
If the truncation has a single possible degree, we identify it naturally with
the cohomology object placed in that degree.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Category Limits

private theorem shift_back_naturality {C : Type*} [Category* C] [HasShift C ℤ]
    {X Y A B : C} (f : X ⟶ Y) (g : A ⟶ B) (i j : ℤ)
    (h : i + j = 0) (e : X⟦i⟧ ≅ A) (e' : Y⟦i⟧ ≅ B) (w : f⟦i⟧' ≫ e'.hom = e.hom ≫ g) :
    f ≫ (((shiftFunctorCompIsoId C i j h).app Y).symm ≪≫
      (shiftFunctor C j).mapIso e').hom =
    (((shiftFunctorCompIsoId C i j h).app X).symm ≪≫
      (shiftFunctor C j).mapIso e).hom ≫ g⟦j⟧' := by
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hf := (shiftFunctorCompIsoId C i j h).inv.naturality f
  dsimp only [Functor.id_map, Functor.comp_map] at hf
  erw [← assoc, hf]
  rw [assoc, assoc, ← Functor.map_comp, ← Functor.map_comp, w]
  rfl

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (t : TStructure C)

/-- An object concentrated in degree `i`, shifted to the heart, is its own
degree-`i` cohomology. -/
noncomputable def shiftIsoHomologyZeroShift (X : C) (i : ℤ)
    [t.IsLE X i] [t.IsGE X i] :
    X⟦i⟧ ≅ ((t.homologyZero.shift i).obj X).obj := by
  have := t.isLE_shift X i i 0
  have := t.isGE_shift X i i 0
  let Y : t.heart.FullSubcategory :=
    ⟨X⟦i⟧, (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  exact t.heart.ι.mapIso ((t.heartιCompHomologyZeroIso.app Y).symm ≪≫
    (t.homologyZero.isoShift i).app X)

/-- Naturality of the identification with cohomology for objects of a single degree. -/
@[reassoc]
theorem shiftIsoHomologyZeroShift_hom_naturality {X Y : C} (f : X ⟶ Y) (i : ℤ)
    [t.IsLE X i] [t.IsGE X i] [t.IsLE Y i] [t.IsGE Y i] :
    f⟦i⟧' ≫ (t.shiftIsoHomologyZeroShift Y i).hom =
      (t.shiftIsoHomologyZeroShift X i).hom ≫ ((t.homologyZero.shift i).map f).hom := by
  have := t.isLE_shift X i i 0
  have := t.isGE_shift X i i 0
  have := t.isLE_shift Y i i 0
  have := t.isGE_shift Y i i 0
  let X' : t.heart.FullSubcategory :=
    ⟨X⟦i⟧, (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  let Y' : t.heart.FullSubcategory :=
    ⟨Y⟦i⟧, (t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩⟩
  let g : X' ⟶ Y' := ObjectProperty.homMk (f⟦i⟧')
  have e := t.heartιCompHomologyZeroIso.inv.naturality_assoc g
    ((t.homologyZero.isoShift i).hom.app Y)
  dsimp only [Functor.id_map, Functor.comp_map] at e
  have e' := (t.homologyZero.isoShift i).hom.naturality f
  rw [show t.homologyZero.map (t.heart.ι.map g) ≫ _ = _ from e'] at e
  exact congrArg (fun k ↦ k.hom) (e.trans (assoc _ _ _).symm)

variable [IsTriangulated C]

/-- The map from the lower truncation induces an isomorphism in degrees below the cut. -/
theorem isIso_homologyZero_shift_map_truncLTι (X : C) (i n : ℤ) (hi : i < n) :
    IsIso ((t.homologyZero.shift i).map ((t.truncLTι n).app X)) := by
  rw [← NatIso.isIso_map_iff (t.homologyZero.isoShift i), Functor.comp_map]
  let := TauCeti.shiftFunctorCommShift C i
  have := TauCeti.isTriangulated_shiftFunctor C i
  have hT := (shiftFunctor C i).map_distinguished _ (t.triangleLTGE_distinguished n X)
  have := t.isGE_truncGE_obj X n (i + 1)
  have : IsIso ((t.truncLE 0).map (((t.truncLTι n).app X)⟦i⟧')) := by
    simpa using t.isIso₁_truncLE_map_of_isGE _ hT 0 1 rfl
      (by dsimp; exact t.isGE_shift ((t.truncGE n).obj X) (i + 1) i 1)
  exact t.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- The map to the upper truncation induces an isomorphism at and above the cut. -/
theorem isIso_homologyZero_shift_map_truncGEπ (X : C) (i n : ℤ) (hi : n ≤ i) :
    IsIso ((t.homologyZero.shift i).map ((t.truncGEπ n).app X)) := by
  rw [← NatIso.isIso_map_iff (t.homologyZero.isoShift i), Functor.comp_map]
  let := TauCeti.shiftFunctorCommShift C i
  have := TauCeti.isTriangulated_shiftFunctor C i
  have hT := (shiftFunctor C i).map_distinguished _ (t.triangleLTGE_distinguished n X)
  have := t.isLE_truncLT_obj X n (i - 1)
  have : IsIso ((t.truncGE 0).map (((t.truncGEπ n).app X)⟦i⟧')) := by
    simpa using t.isIso₂_truncGE_map_of_isLE _ hT (-1) 0 rfl
      (by dsimp; exact t.isLE_shift ((t.truncLT n).obj X) (i - 1) i (-1))
  exact t.isIso_homologyZero_map_of_isIso_truncGE_map _

/-- If `X` is bounded below by `n - 1`, its lower truncation
at `n` is the cohomology in degree `n - 1` placed there. -/
noncomputable def truncLTIsoShiftHomologyZero (X : C) (n : ℤ) [t.IsGE X (n - 1)] :
    (t.truncLT n).obj X ≅ ((t.homologyZero.shift (n - 1)).obj X).obj⟦1 - n⟧ := by
  have := t.isLE_truncLT_obj X n (n - 1)
  have := t.isIso_homologyZero_shift_map_truncLTι X (n - 1) n (by lia)
  exact ((shiftFunctorCompIsoId C (n - 1) (1 - n) (by lia)).app _).symm ≪≫
    (shiftFunctor C (1 - n)).mapIso
      (t.shiftIsoHomologyZeroShift _ (n - 1) ≪≫
        t.heart.ι.mapIso (asIso ((t.homologyZero.shift (n - 1)).map ((t.truncLTι n).app X))))

/-- If `X` is bounded above by `n`, its upper truncation at `n` is the cohomology
in degree `n` placed there. -/
noncomputable def truncGEIsoShiftHomologyZero (X : C) (n : ℤ) [t.IsLE X n] :
    (t.truncGE n).obj X ≅ ((t.homologyZero.shift n).obj X).obj⟦-n⟧ := by
  have := t.isIso_homologyZero_shift_map_truncGEπ X n n le_rfl
  exact ((shiftFunctorCompIsoId C n (-n) (by lia)).app _).symm ≪≫
    (shiftFunctor C (-n)).mapIso
      (t.shiftIsoHomologyZeroShift _ n ≪≫
        t.heart.ι.mapIso (asIso ((t.homologyZero.shift n).map ((t.truncGEπ n).app X))).symm)

/-- Naturality of the cohomology description of the lower truncation. -/
@[reassoc]
theorem truncLTIsoShiftHomologyZero_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℤ)
    [t.IsGE X (n - 1)] [t.IsGE Y (n - 1)] :
    (t.truncLT n).map f ≫ (t.truncLTIsoShiftHomologyZero Y n).hom =
      (t.truncLTIsoShiftHomologyZero X n).hom ≫
        (((t.homologyZero.shift (n - 1)).map f).hom)⟦1 - n⟧' := by
  have := t.isLE_truncLT_obj X n (n - 1)
  have := t.isLE_truncLT_obj Y n (n - 1)
  unfold truncLTIsoShiftHomologyZero
  apply shift_back_naturality
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [t.shiftIsoHomologyZeroShift_hom_naturality_assoc, assoc]
  congr 1
  change t.heart.ι.map _ ≫ t.heart.ι.map _ = t.heart.ι.map _ ≫ t.heart.ι.map _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
    (t.truncLTι n).naturality, Functor.id_map]

/-- Naturality of the cohomology description of the upper truncation. -/
@[reassoc]
theorem truncGEIsoShiftHomologyZero_hom_naturality {X Y : C} (f : X ⟶ Y) (n : ℤ)
    [t.IsLE X n] [t.IsLE Y n] :
    (t.truncGE n).map f ≫ (t.truncGEIsoShiftHomologyZero Y n).hom =
      (t.truncGEIsoShiftHomologyZero X n).hom ≫ (((t.homologyZero.shift n).map f).hom)⟦-n⟧' := by
  have := t.isIso_homologyZero_shift_map_truncGEπ X n n le_rfl
  have := t.isIso_homologyZero_shift_map_truncGEπ Y n n le_rfl
  unfold truncGEIsoShiftHomologyZero
  apply shift_back_naturality
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [t.shiftIsoHomologyZeroShift_hom_naturality_assoc, assoc]
  congr 1
  change t.heart.ι.map _ ≫ t.heart.ι.map _ = t.heart.ι.map _ ≫ t.heart.ι.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp,
    asIso_hom, asIso_hom, ← Functor.map_comp, ← Functor.map_comp, ← (t.truncGEπ n).naturality,
    Functor.id_map]

end CategoryTheory.Triangulated.TStructure
