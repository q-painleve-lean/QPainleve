/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.TruncationCohomology

/-! # Endpoint cohomology under a triangulated functor -/

public noncomputable section

namespace CategoryTheory.Triangulated.TStructure

open Category Limits

variable {C : Type*} {D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [Pretriangulated C] [Pretriangulated D] [IsTriangulated D]
  (v : TStructure C) (t : TStructure D) (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- If the image of the lower truncation is strictly below degree `k`, the projection
to the upper truncation preserves degree-`k` cohomology after applying `F`. -/
theorem isIso_homologyZero_shift_map_map_truncGEπ (X : C) (n k : ℤ)
    (h : t.IsLE (F.obj ((v.truncLT n).obj X)) (k - 1)) :
    IsIso ((t.homologyZero.shift k).map (F.map ((v.truncGEπ n).app X))) := by
  have hT := F.map_distinguished _ (v.triangleLTGE_distinguished n X)
  have hz (j : ℤ) (hj : k - 1 < j) :=
    t.isZero_homologyZero_shift_obj_of_isLE (F.obj ((v.truncLT n).obj X)) (k - 1) j hj
  have hm := (t.homologyZero.homologySequence_mono_shift_map_mor₂_iff _ hT k).mpr
    ((hz k (by lia)).eq_of_src _ _)
  have he := (t.homologyZero.homologySequence_epi_shift_map_mor₂_iff _ hT k (k + 1) rfl).mpr
    ((hz (k + 1) (by lia)).eq_of_tgt _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hm he

/-- If the image of the upper truncation is strictly above degree `k`, the inclusion
of the lower truncation preserves degree-`k` cohomology after applying `F`. -/
theorem isIso_homologyZero_shift_map_map_truncLTι (X : C) (n k : ℤ)
    (h : t.IsGE (F.obj ((v.truncGE n).obj X)) (k + 1)) :
    IsIso ((t.homologyZero.shift k).map (F.map ((v.truncLTι n).app X))) := by
  have hT := F.map_distinguished _ (v.triangleLTGE_distinguished n X)
  have hz (j : ℤ) (hj : j < k + 1) :=
    t.isZero_homologyZero_shift_obj_of_isGE (F.obj ((v.truncGE n).obj X)) (k + 1) j hj
  have hm := (t.homologyZero.homologySequence_mono_shift_map_mor₁_iff _ hT (k - 1) k
    (by lia)).mpr ((hz (k - 1) (by lia)).eq_of_src _ _)
  have he := (t.homologyZero.homologySequence_epi_shift_map_mor₁_iff _ hT k).mpr
    ((hz k (by lia)).eq_of_tgt _ _)
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ hm he

/-- The top cohomology of `X`, placed in its original degree, computes degree-`k`
cohomology after applying `F` if the lower truncation maps strictly below `k`. -/
def homologyZeroShiftObjIsoOfIsLE (X : C) (n k : ℤ) [v.IsLE X n]
    (h : t.IsLE (F.obj ((v.truncLT n).obj X)) (k - 1)) :
    (t.homologyZero.shift k).obj (F.obj X) ≅
      (t.homologyZero.shift k).obj (F.obj (((v.homologyZero.shift n).obj X).obj⟦-n⟧)) :=
  have := v.isIso_homologyZero_shift_map_map_truncGEπ t F X n k h
  asIso ((t.homologyZero.shift k).map (F.map ((v.truncGEπ n).app X))) ≪≫
    (t.homologyZero.shift k).mapIso (F.mapIso (v.truncGEIsoShiftHomologyZero X n))

/-- The bottom cohomology of `X`, placed in its original degree, computes degree-`k`
cohomology after applying `F` if the upper truncation maps strictly above `k`. -/
def homologyZeroShiftObjIsoOfIsGE (X : C) (n k : ℤ) [v.IsGE X (n - 1)]
    (h : t.IsGE (F.obj ((v.truncGE n).obj X)) (k + 1)) :
    (t.homologyZero.shift k).obj (F.obj X) ≅
      (t.homologyZero.shift k).obj (F.obj (((v.homologyZero.shift (n - 1)).obj X).obj⟦1 - n⟧)) :=
  have := v.isIso_homologyZero_shift_map_map_truncLTι t F X n k h
  (asIso ((t.homologyZero.shift k).map (F.map ((v.truncLTι n).app X)))).symm ≪≫
    (t.homologyZero.shift k).mapIso (F.mapIso (v.truncLTIsoShiftHomologyZero X n))

/-- The upper comparison is induced by projection to the upper truncation. -/
theorem homologyZeroShiftObjIsoOfIsLE_hom (X : C) (n k : ℤ) [v.IsLE X n]
    (h : t.IsLE (F.obj ((v.truncLT n).obj X)) (k - 1)) :
    (v.homologyZeroShiftObjIsoOfIsLE t F X n k h).hom =
      (t.homologyZero.shift k).map (F.map ((v.truncGEπ n).app X)) ≫
        (t.homologyZero.shift k).map (F.map (v.truncGEIsoShiftHomologyZero X n).hom) := by
  unfold homologyZeroShiftObjIsoOfIsLE
  rfl

/-- The lower comparison uses the inverse of cohomology of the inclusion. -/
theorem homologyZeroShiftObjIsoOfIsGE_hom (X : C) (n k : ℤ) [v.IsGE X (n - 1)]
    (h : t.IsGE (F.obj ((v.truncGE n).obj X)) (k + 1)) :
    letI := v.isIso_homologyZero_shift_map_map_truncLTι t F X n k h
    (v.homologyZeroShiftObjIsoOfIsGE t F X n k h).hom =
      inv ((t.homologyZero.shift k).map (F.map ((v.truncLTι n).app X))) ≫
        (t.homologyZero.shift k).map (F.map (v.truncLTIsoShiftHomologyZero X n).hom) := by
  unfold homologyZeroShiftObjIsoOfIsGE
  rfl

/-- Naturality of the upper endpoint comparison. -/
@[reassoc]
theorem homologyZeroShiftObjIsoOfIsLE_hom_naturality {X Y : C} (f : X ⟶ Y) (n k : ℤ)
    [v.IsLE X n] [v.IsLE Y n]
    (hX : t.IsLE (F.obj ((v.truncLT n).obj X)) (k - 1))
    (hY : t.IsLE (F.obj ((v.truncLT n).obj Y)) (k - 1)) :
    (t.homologyZero.shift k).map (F.map f) ≫
        (v.homologyZeroShiftObjIsoOfIsLE t F Y n k hY).hom =
      (v.homologyZeroShiftObjIsoOfIsLE t F X n k hX).hom ≫
        (t.homologyZero.shift k).map (F.map (((v.homologyZero.shift n).map f).hom⟦-n⟧')) := by
  dsimp only [homologyZeroShiftObjIsoOfIsLE, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  simp only [← Functor.map_comp]
  have hi := (v.truncGEπ n).naturality f
  dsimp only [Functor.id_map] at hi
  rw [← assoc, hi, assoc,
    v.truncGEIsoShiftHomologyZero_hom_naturality, assoc]

/-- Naturality of the lower endpoint comparison. -/
@[reassoc]
theorem homologyZeroShiftObjIsoOfIsGE_hom_naturality {X Y : C} (f : X ⟶ Y) (n k : ℤ)
    [v.IsGE X (n - 1)] [v.IsGE Y (n - 1)]
    (hX : t.IsGE (F.obj ((v.truncGE n).obj X)) (k + 1))
    (hY : t.IsGE (F.obj ((v.truncGE n).obj Y)) (k + 1)) :
    (t.homologyZero.shift k).map (F.map f) ≫
        (v.homologyZeroShiftObjIsoOfIsGE t F Y n k hY).hom =
      (v.homologyZeroShiftObjIsoOfIsGE t F X n k hX).hom ≫
        (t.homologyZero.shift k).map
          (F.map (((v.homologyZero.shift (n - 1)).map f).hom⟦1 - n⟧')) := by
  have := v.isIso_homologyZero_shift_map_map_truncLTι t F X n k hX
  have := v.isIso_homologyZero_shift_map_map_truncLTι t F Y n k hY
  dsimp only [homologyZeroShiftObjIsoOfIsGE, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  have hi := (v.truncLTι n).naturality f
  dsimp only [Functor.id_map] at hi
  rw [assoc, Iso.eq_inv_comp, asIso_hom, ← assoc, ← Functor.map_comp, ← Functor.map_comp,
    ← hi, Functor.map_comp, Functor.map_comp,
    assoc, asIso_inv, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
    v.truncLTIsoShiftHomologyZero_hom_naturality, Functor.map_comp, Functor.map_comp]

end CategoryTheory.Triangulated.TStructure
