/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Basic
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Extremal
public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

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

/-- The two bounds of the intermediate heart give boundedness in the
ambient derived category. -/
theorem bounded_obj_obj : t.bounded K.obj.obj :=
  ⟨⟨_, h.isGE_obj_obj K⟩, ⟨_, h.isLE_obj_obj K⟩⟩

/-- The lower endpoint of the truncation sequence is naturally the lower
cohomology sheaf placed in degree `n - 1` in the ambient derived category. -/
noncomputable def truncationπ₁IsoSingleFunctor :
    h.truncation ⋙ ShortComplex.π₁ ⋙ v.heart.ι ⋙ D.ι ≅
      v.heart.ι ⋙ D.ι ⋙ homologyFunctor C (n - 1) ⋙ singleFunctor C (n - 1) :=
  Functor.isoWhiskerLeft v.heart.ι
    (Functor.isoWhiskerRight ((D.tStructure t).truncLEIsoTruncLT (n - 1) n (by lia)).symm D.ι ≪≫
      D.ι.truncLECompIso (D.tStructure t) t (n - 1)) ≪≫
    NatIso.ofComponents (fun K ↦ by
      have := h.isGE_obj_obj K
      exact truncLTIsoSingleFunctor K.obj.obj (n - 1)) fun {K L} f ↦ by
        have := h.isGE_obj_obj K
        have := h.isGE_obj_obj L
        exact truncLTIsoSingleFunctor_hom_naturality (n - 1) f.hom.hom

@[simp] theorem truncationπ₁IsoSingleFunctor_hom_app :
    letI := h.isGE_obj_obj K
    h.truncationπ₁IsoSingleFunctor.hom.app K =
      D.ι.map (((D.tStructure t).truncLEIsoTruncLT (n - 1) n (by lia)).inv.app K.obj) ≫
        (D.ι.truncLECompIso (D.tStructure t) t (n - 1)).hom.app K.obj ≫
          (truncLTIsoSingleFunctor K.obj.obj (n - 1)).hom := by
  exact Category.assoc _ _ _

/-- The upper endpoint of the truncation sequence is naturally the upper
cohomology sheaf placed in degree `n`. -/
noncomputable def truncationπ₃IsoSingleFunctor :
    h.truncation ⋙ ShortComplex.π₃ ⋙ v.heart.ι ⋙ D.ι ≅
      v.heart.ι ⋙ D.ι ⋙ homologyFunctor C n ⋙ singleFunctor C n :=
  Functor.isoWhiskerLeft v.heart.ι (D.ι.truncGECompIso (D.tStructure t) t n) ≪≫
    NatIso.ofComponents (fun K ↦ by
      have := h.isLE_obj_obj K
      exact truncGEIsoSingleFunctor K.obj.obj n) fun {K L} f ↦ by
        have := h.isLE_obj_obj K
        have := h.isLE_obj_obj L
        exact truncGEIsoSingleFunctor_hom_naturality n f.hom.hom

@[simp] theorem truncationπ₃IsoSingleFunctor_hom_app :
    letI := h.isLE_obj_obj K
    h.truncationπ₃IsoSingleFunctor.hom.app K =
      (D.ι.truncGECompIso (D.tStructure t) t n).hom.app K.obj ≫
        (truncGEIsoSingleFunctor K.obj.obj n).hom := (rfl)

end CategoryTheory.Triangulated.TStructure.IsIntermediate
