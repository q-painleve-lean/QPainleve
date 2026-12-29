/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-! # The two cohomology objects of an intermediate heart in a derived category -/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure

universe w

namespace CategoryTheory.Triangulated.TStructure.IsIntermediate

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : ObjectProperty (DerivedCategory C)} [D.IsTriangulated] [D.HasInducedTStructure t]
    {v : TStructure D.FullSubcategory} {n : ℤ} (h : v.IsIntermediate (D.tStructure t) n)
    (K : v.heart.FullSubcategory)

include h

theorem isGE_obj_obj : K.obj.obj.IsGE (n - 1) :=
  (D.tStructure_isGE_iff t _ _).mp ⟨h.ge _ K.property.2⟩

theorem isLE_obj_obj : K.obj.obj.IsLE n :=
  (D.tStructure_isLE_iff t _ _).mp ⟨h.le _ K.property.1⟩

/-- The subobject in the truncation sequence is the lower cohomology
sheaf placed in degree `n - 1` in the ambient derived category. -/
theorem nonempty_iso_truncation_X₁_singleFunctor :
    Nonempty ((h.truncation.obj K).X₁.obj.obj ≅
      (singleFunctor C (n - 1)).obj ((homologyFunctor C (n - 1)).obj K.obj.obj)) := by
  have := h.isGE_obj_obj K
  let e := (D.ι.truncLECompIso (D.tStructure t) t (n - 1)).app K.obj
  let A := (t.truncLT (n - 1 + 1)).obj K.obj.obj
  have ha : A.IsGE (n - 1) := t.isGE_truncLT_obj K.obj.obj (n - 1) (n - 1 + 1)
  have hi := (t.isGE_iff_isIso_truncGEπ_app (n - 1) A).mp ha
  let ea : A ≅ (t.truncGE (n - 1)).obj A := asIso ((t.truncGEπ (n - 1)).app A)
  exact ⟨D.ι.mapIso (((D.tStructure t).truncLEIsoTruncLT (n - 1) n (by lia)).symm.app K.obj) ≪≫
    e ≪≫ ea ≪≫ truncGETruncLTIsoSingleFunctor K.obj.obj (n - 1)⟩

/-- The quotient in the truncation sequence is the upper cohomology
sheaf placed in degree `n`. -/
theorem nonempty_iso_truncation_X₃_singleFunctor :
    Nonempty ((h.truncation.obj K).X₃.obj.obj ≅
      (singleFunctor C n).obj ((homologyFunctor C n).obj K.obj.obj)) := by
  have := h.isLE_obj_obj K
  have := isIso_homologyFunctor_map_truncGEπ_app K.obj.obj (le_refl n)
  exact ⟨(D.ι.truncGECompIso (D.tStructure t) t n).app K.obj ≪≫
    isoSingleFunctorHomology ((t.truncGE n).obj K.obj.obj) n ≪≫
      (singleFunctor C n).mapIso
        (asIso ((homologyFunctor C n).map ((t.truncGEπ n).app K.obj.obj))).symm⟩

end CategoryTheory.Triangulated.TStructure.IsIntermediate
