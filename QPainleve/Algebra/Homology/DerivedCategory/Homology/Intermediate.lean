/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Criterion
public import TauCeti.Algebra.Homology.DerivedCategory.Heart
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-! # The usual cohomology objects of an intermediate heart after realization -/

public noncomputable section

open CategoryTheory Limits Triangulated DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  (F : C ⥤ DerivedCategory A) [F.CommShift ℤ] [F.IsTriangulated]
  (v t : TStructure C) [F.TExact t DerivedCategory.TStructure.t]

local notation "stdT" => DerivedCategory.TStructure.t (C := A)

variable {v t} {n : ℤ} (h : v.IsIntermediate t n)

local notation "G" => (v.heart.ι ⋙ F)

/-- The first term is naturally the lower cohomology in its original degree. -/
def truncationπ₁IsoSingleFunctor :
    h.truncation ⋙ ShortComplex.π₁ ⋙ v.heart.ι ⋙ F ≅
      G ⋙ homologyFunctor A (n - 1) ⋙ singleFunctor A (n - 1) := by
  let e : t.truncLT n ⋙ F ≅ F ⋙ (stdT).truncLT (n - 1 + 1) :=
    isoWhiskerRight (t.truncLEIsoTruncLT (n - 1) n (sub_add_cancel n 1)).symm F ≪≫
      F.truncLECompIso t stdT (n - 1) ≪≫
      isoWhiskerLeft F ((stdT).truncLEIsoTruncLT (n - 1) (n - 1 + 1) rfl)
  let α := whiskerLeft (G ⋙ (stdT).truncLT (n - 1 + 1)) ((stdT).truncGEπ (n - 1))
  have (X : v.heart.FullSubcategory) : IsIso (α.app X) := by
    have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
    have := F.isGE_obj t stdT X.obj (n - 1)
    exact inferInstanceAs (IsIso (((stdT).truncGEπ (n - 1)).app
      (((stdT).truncLT (n - 1 + 1)).obj (F.obj X.obj))))
  let eα := NatIso.ofComponents (fun X ↦ asIso (α.app X)) (fun f ↦ α.naturality f)
  exact isoWhiskerLeft v.heart.ι e ≪≫ eα ≪≫ isoWhiskerLeft G
    (truncGETruncLTIsoHomologyFunctorCompSingleFunctor (n - 1))

/-- The third term is naturally the upper cohomology in its original degree. -/
def truncationπ₃IsoSingleFunctor :
    h.truncation ⋙ ShortComplex.π₃ ⋙ v.heart.ι ⋙ F ≅
      G ⋙ homologyFunctor A n ⋙ singleFunctor A n := by
  let α := whiskerLeft G ((stdT).truncLTι (n + 1))
  have (X : v.heart.FullSubcategory) : IsIso (α.app X) := by
    have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
    exact ((stdT).isLE_iff_isIso_truncLTι_app n (n + 1) rfl (F.obj X.obj)).mp
      (F.isLE_obj t stdT X.obj n)
  let eα := NatIso.ofComponents (fun X ↦ asIso (α.app X)) (fun f ↦ α.naturality f)
  exact isoWhiskerLeft v.heart.ι (F.truncGECompIso t stdT n) ≪≫
    isoWhiskerRight eα.symm ((stdT).truncGE n) ≪≫
    isoWhiskerLeft G (truncGETruncLTIsoHomologyFunctorCompSingleFunctor n)

variable (X : v.heart.FullSubcategory)

@[simp] theorem truncationπ₁IsoSingleFunctor_hom_app :
    (F.truncationπ₁IsoSingleFunctor h).hom.app X =
      (F.map ((t.truncLEIsoTruncLT (n - 1) n (sub_add_cancel n 1)).inv.app X.obj) ≫
        (F.truncLECompIso t stdT (n - 1)).hom.app X.obj ≫
        ((stdT).truncLEIsoTruncLT (n - 1) (n - 1 + 1) rfl).hom.app (F.obj X.obj)) ≫
        ((stdT).truncGEπ (n - 1)).app (((stdT).truncLT (n - 1 + 1)).obj (F.obj X.obj)) ≫
        (truncGETruncLTIsoSingleFunctor (F.obj X.obj) (n - 1)).hom := by
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_hom_app]
  rfl

@[simp] theorem truncationπ₁IsoSingleFunctor_inv_app :
    (F.truncationπ₁IsoSingleFunctor h).inv.app X =
    by
      have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
      have := F.isGE_obj t stdT X.obj (n - 1)
      exact ((truncGETruncLTIsoSingleFunctor (F.obj X.obj) (n - 1)).inv ≫
        CategoryTheory.inv (((stdT).truncGEπ (n - 1)).app
          (((stdT).truncLT (n - 1 + 1)).obj (F.obj X.obj)))) ≫
        (((stdT).truncLEIsoTruncLT (n - 1) (n - 1 + 1) rfl).inv.app (F.obj X.obj) ≫
          (F.truncLECompIso t stdT (n - 1)).inv.app X.obj) ≫
        F.map ((t.truncLEIsoTruncLT (n - 1) n (sub_add_cancel n 1)).hom.app X.obj) := by
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_inv_app]
  rfl

@[simp] theorem truncationπ₃IsoSingleFunctor_hom_app :
    (F.truncationπ₃IsoSingleFunctor h).hom.app X =
    by
      have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
      have := ((stdT).isLE_iff_isIso_truncLTι_app n (n + 1) rfl (F.obj X.obj)).mp
        (F.isLE_obj t stdT X.obj n)
      exact (F.truncGECompIso t stdT n).hom.app X.obj ≫
        ((stdT).truncGE n).map (CategoryTheory.inv (((stdT).truncLTι (n + 1)).app (F.obj X.obj))) ≫
        (truncGETruncLTIsoSingleFunctor (F.obj X.obj) n).hom := by
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_hom_app]
  rfl

@[simp] theorem truncationπ₃IsoSingleFunctor_inv_app :
    (F.truncationπ₃IsoSingleFunctor h).inv.app X =
      ((truncGETruncLTIsoSingleFunctor (F.obj X.obj) n).inv ≫
        ((stdT).truncGE n).map (((stdT).truncLTι (n + 1)).app (F.obj X.obj))) ≫
        (F.truncGECompIso t stdT n).inv.app X.obj := by
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_inv_app]
  rfl

end CategoryTheory.Functor
