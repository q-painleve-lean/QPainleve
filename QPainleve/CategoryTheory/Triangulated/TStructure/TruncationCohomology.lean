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
  exact asIso (t.toHomologyZero (X⟦i⟧)) ≪≫
    t.heart.ι.mapIso ((t.homologyZero.isoShift i).app X)

/-- The comparison uses the canonical map to degree-zero cohomology after shifting. -/
@[reassoc]
theorem shiftIsoHomologyZeroShift_hom (X : C) (i : ℤ) [t.IsLE X i] [t.IsGE X i] :
    have := t.isLE_shift X i i 0
    (t.shiftIsoHomologyZeroShift X i).hom =
      t.toHomologyZero (X⟦i⟧) ≫ ((t.homologyZero.isoShift i).hom.app X).hom := by
  rfl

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
  dsimp only [shiftIsoHomologyZeroShift, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  rw [t.toHomologyZero_naturality_assoc, assoc]
  exact congrArg (t.toHomologyZero (X⟦i⟧) ≫ ·)
    (congrArg (fun k ↦ k.hom) (t.homologyZero.isoShift_hom_naturality i f))

/-- The map from the lower truncation induces an isomorphism in degrees below the cut. -/
theorem isIso_homologyZero_shift_map_truncLTι (X : C) (i n : ℤ) (hi : i < n) :
    IsIso ((t.homologyZero.shift i).map ((t.truncLTι n).app X)) := by
  rw [← NatIso.isIso_map_iff (t.homologyZero.isoShift i), Functor.comp_map]
  let e := shiftEquiv' C (-i) i (by lia)
  let adj := e.toAdjunction
  let f : (t.truncLT n).obj X ⟶ X := (t.truncLTι n).app X
  -- Move the source back across the shift to apply the universal property of τ < n.
  have bij (Y : C) [t.IsLE Y 0] :
      Function.Bijective (fun g : Y ⟶ ((t.truncLT n).obj X)⟦i⟧ ↦ g ≫ f⟦i⟧') := by
    have : t.IsLE (e.functor.obj Y) (n - 1) := by
      have := t.isLE_shift Y 0 (-i) i
      exact t.isLE_of_le (Y⟦-i⟧) i _
    constructor
    · intro g g' h
      apply (adj.homEquiv Y _).symm.injective
      apply t.to_truncLT_obj_ext
      exact (adj.homEquiv_naturality_right_symm g f).symm.trans
        ((congrArg (adj.homEquiv Y X).symm h).trans (adj.homEquiv_naturality_right_symm g' f))
    · intro g
      refine ⟨adj.homEquiv Y _ (t.liftTruncLT ((adj.homEquiv Y X).symm g) (n - 1) n
        (by lia)), ?_⟩
      change adj.homEquiv _ _ _ ≫ e.inverse.map f = _
      rw [← adj.homEquiv_naturality_right, t.liftTruncLT_ι,
        Equiv.apply_symm_apply]
  have : IsIso ((t.truncLE 0).map (f⟦i⟧')) := by
    obtain ⟨k, hk⟩ := (bij ((t.truncLE 0).obj (X⟦i⟧))).surjective ((t.truncLEι 0).app _)
    change k ≫ f⟦i⟧' = _ at hk
    refine ⟨t.liftTruncLE k 0, t.to_truncLE_obj_ext ?_, t.to_truncLE_obj_ext ?_⟩
    · apply (bij _).injective
      simp [hk]
    · simp [hk]
  exact t.isIso_homologyZero_map_of_isIso_truncLE_map _

/-- The map to the upper truncation induces an isomorphism at and above the cut. -/
theorem isIso_homologyZero_shift_map_truncGEπ [IsTriangulated C] (X : C) (i n : ℤ) (hi : n ≤ i) :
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

/-- For an object bounded above by the cut, the projection preserves top cohomology. -/
theorem isIso_homologyZero_shift_map_truncGEπ_of_isLE (X : C) (n : ℤ) [t.IsLE X n] :
    IsIso ((t.homologyZero.shift n).map ((t.truncGEπ n).app X)) := by
  rw [← NatIso.isIso_map_iff (t.homologyZero.isoShift n), Functor.comp_map]
  let := TauCeti.shiftFunctorCommShift C n
  have := TauCeti.isTriangulated_shiftFunctor C n
  have hT := (shiftFunctor C n).map_distinguished _ (t.triangleLTGE_distinguished n X)
  have := t.isLE_shift X n n 0
  have := t.isLE_shift ((t.truncGE n).obj X) n n 0
  have := t.isGE_shift ((t.truncGE n).obj X) n n 0
  have : IsIso ((t.truncGE 0).map (((t.truncGEπ n).app X)⟦n⟧')) := by
    rw [t.isIso_truncGE_map_iff _ (-1) 0 rfl]
    refine ⟨_, ((t.truncLTι n).app X)⟦n⟧', inv ((t.truncGEπ 0).app (((t.truncGE n).obj X)⟦n⟧)) ≫
      ((shiftFunctor C n).mapTriangle.obj ((t.triangleLTGE n).obj X)).mor₃,
      Pretriangulated.isomorphic_distinguished _ hT _ ?_,
      t.isLE_shift ((t.truncLT n).obj X) (n - 1) n (-1)⟩
    exact Iso.symm (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
      (asIso ((t.truncGEπ 0).app (((t.truncGE n).obj X)⟦n⟧))) (by simp) (by simp) (by simp))
  exact t.isIso_homologyZero_map_of_isIso_truncGE_map_of_isLE (X := X⟦n⟧) _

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

/-- The lower comparison shifts back the cohomology map of the truncation inclusion. -/
@[reassoc]
theorem truncLTIsoShiftHomologyZero_hom (X : C) (n : ℤ) [t.IsGE X (n - 1)] :
    have := t.isLE_truncLT_obj X n (n - 1)
    (t.truncLTIsoShiftHomologyZero X n).hom =
      (shiftFunctorCompIsoId C (n - 1) (1 - n) (by lia)).inv.app ((t.truncLT n).obj X) ≫
        ((t.shiftIsoHomologyZeroShift ((t.truncLT n).obj X) (n - 1)).hom ≫
          ((t.homologyZero.shift (n - 1)).map ((t.truncLTι n).app X)).hom)⟦1 - n⟧' := by
  rfl

/-- If `X` is bounded above by `n`, its upper truncation at `n` is the cohomology
in degree `n` placed there. -/
noncomputable def truncGEIsoShiftHomologyZero (X : C) (n : ℤ) [t.IsLE X n] :
    (t.truncGE n).obj X ≅ ((t.homologyZero.shift n).obj X).obj⟦-n⟧ := by
  have := t.isIso_homologyZero_shift_map_truncGEπ_of_isLE X n
  exact ((shiftFunctorCompIsoId C n (-n) (by lia)).app _).symm ≪≫
    (shiftFunctor C (-n)).mapIso
      (t.shiftIsoHomologyZeroShift _ n ≪≫
        t.heart.ι.mapIso (asIso ((t.homologyZero.shift n).map ((t.truncGEπ n).app X))).symm)

/-- The upper comparison shifts back the inverse cohomology map of the projection. -/
@[reassoc]
theorem truncGEIsoShiftHomologyZero_hom (X : C) (n : ℤ) [t.IsLE X n] :
    have := t.isIso_homologyZero_shift_map_truncGEπ_of_isLE X n
    (t.truncGEIsoShiftHomologyZero X n).hom =
      (shiftFunctorCompIsoId C n (-n) (by lia)).inv.app ((t.truncGE n).obj X) ≫
        ((t.shiftIsoHomologyZeroShift ((t.truncGE n).obj X) n).hom ≫
          (inv ((t.homologyZero.shift n).map ((t.truncGEπ n).app X))).hom)⟦-n⟧' := by
  rfl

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
  apply (shiftEquiv' C (n - 1) (1 - n) (by lia)).toAdjunction.homEquiv_naturality_left_square
  dsimp only [shiftEquiv', Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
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
  have := t.isIso_homologyZero_shift_map_truncGEπ_of_isLE X n
  have := t.isIso_homologyZero_shift_map_truncGEπ_of_isLE Y n
  unfold truncGEIsoShiftHomologyZero
  apply (shiftEquiv' C n (-n) (by lia)).toAdjunction.homEquiv_naturality_left_square
  dsimp only [shiftEquiv', Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [t.shiftIsoHomologyZeroShift_hom_naturality_assoc, assoc]
  congr 1
  change t.heart.ι.map _ ≫ t.heart.ι.map _ = t.heart.ι.map _ ≫ t.heart.ι.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp,
    asIso_hom, asIso_hom, ← Functor.map_comp, ← Functor.map_comp, ← (t.truncGEπ n).naturality,
    Functor.id_map]

end CategoryTheory.Triangulated.TStructure
