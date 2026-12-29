/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Detection
public import TauCeti.CategoryTheory.Triangulated.TStructure.Induced
public import TauCeti.CategoryTheory.Triangulated.TStructure.Bounded

/-!
# Restricting a t-structure by vertex truncations

For a triangulated subcategory of diagrams, a restriction of the ambient
t-structure exists exactly when the nonpositive vertex truncations can be
realized by a single morphism of diagrams in the subcategory. Completing this
morphism to a triangle gives the positive truncation as well. This criterion
can handle conditions coupling different vertices.

Independent conditions on the vertices are treated by pulling back and
intersecting triangulated subcategories stable under the vertex truncations.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated

namespace CategoryTheory

section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] (t : TStructure C) [P.HasInducedTStructure t]

/-- Boundedness in the induced t-structure is detected in the ambient category. -/
theorem ObjectProperty.tStructure_bounded_iff (X : P.FullSubcategory) :
    (P.tStructure t).bounded X ↔ t.bounded X.obj := by
  simp only [TStructure.mem_bounded_iff, P.tStructure_isGE_iff, P.tStructure_isLE_iff]

/-- The induced t-structure is bounded precisely on subcategories of bounded objects. -/
theorem ObjectProperty.bounded_tStructure_iff_le_bounded :
    (∀ X, (P.tStructure t).bounded X) ↔ P ≤ t.bounded :=
  ⟨fun h X hX ↦ (P.tStructure_bounded_iff t ⟨X, hX⟩).mp (h _),
    fun h X ↦ (P.tStructure_bounded_iff t X).mpr (h _ X.property)⟩

end

/-- Restricting a t-exact functor to a triangulated subcategory with an
induced t-structure remains t-exact. In particular the usual truncation
comparison isomorphisms apply directly to the restricted vertex functors. -/
instance ObjectProperty.tExact_ι_comp {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (P : ObjectProperty C) [P.IsTriangulated]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (t : TStructure C)
    (u : TStructure D) [P.HasInducedTStructure t] [F.TExact t u] :
    (P.ι ⋙ F).TExact (P.tStructure t) u :=
  (P.tExact_ι t).comp inferInstance

namespace JointlyReflectIsomorphisms

variable {C I : Type*} {D : I → Type*} [Category* C] [∀ i, Category* (D i)]
  [Preadditive C] [∀ i, Preadditive (D i)] [HasZeroObject C] [∀ i, HasZeroObject (D i)]
  [HasShift C ℤ] [∀ i, HasShift (D i) ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ i, ∀ n : ℤ, (shiftFunctor (D i) n).Additive]
  [Pretriangulated C] [∀ i, Pretriangulated (D i)]
  {F : ∀ i, C ⥤ D i} [∀ i, (F i).CommShift ℤ] [∀ i, (F i).IsTriangulated]
  (t : TStructure C) (u : ∀ i, TStructure (D i)) [∀ i, (F i).TExact t (u i)]
  (hF : JointlyReflectIsomorphisms F)

include hF

/-- A single arrow that realizes the vertex truncations in degree zero
suffices to induce a t-structure. Neither a choice of positive truncations
nor functoriality of the chosen arrows is needed. -/
theorem hasInducedTStructure_iff_exists_truncLE
    (P : ObjectProperty C) [P.IsTriangulated] :
    P.HasInducedTStructure t ↔
      ∀ X : P.FullSubcategory, ∃ (A : P.FullSubcategory) (f : A ⟶ X),
        ∀ i, ∃ e : (F i).obj A.obj ≅ ((u i).truncLE 0).obj ((F i).obj X.obj),
          (F i).map f.hom = e.hom ≫ ((u i).truncLEι 0).app ((F i).obj X.obj) := by
  constructor
  · intro ht X
    refine ⟨_, ((P.tStructure t).truncLEι 0).app X, fun i ↦ ?_⟩
    exact ⟨((P.ι ⋙ F i).truncLECompIso (P.tStructure t) (u i) 0).app X,
      ((P.ι ⋙ F i).truncLECompIso_hom_app_truncLEι_app (P.tStructure t) (u i) 0 X).symm⟩
  · intro h
    constructor
    intro X hX
    obtain ⟨A, f, hf⟩ := h ⟨X, hX⟩
    obtain ⟨B, hB, g, δ, hT⟩ := P.distinguished_cocone_triangle f.hom A.property hX
    refine ⟨A.obj, B, (hF.isLE_iff t u _ _).mpr ?_, (hF.isGE_iff t u _ _).mpr ?_,
      f.hom, g, δ, hT, P.le_isoClosure _ A.property, P.le_isoClosure _ hB⟩
    · intro i
      obtain ⟨e, _⟩ := hf i
      exact (u i).isLE_of_iso e.symm 0
    · intro i
      obtain ⟨e, he⟩ := hf i
      let eT := isoTriangleOfIso₁₂ _ _ ((F i).map_distinguished _ hT)
        ((u i).triangleLEGE_distinguished 0 1 rfl ((F i).obj X)) e (Iso.refl _)
        (by rw [Iso.refl_hom, Category.comp_id]; exact he)
      exact (u i).isGE_of_iso (X := ((u i).truncGE 1).obj ((F i).obj X))
        (Triangle.π₃.mapIso eT).symm 1

end JointlyReflectIsomorphisms

namespace ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An arbitrary intersection of strictly full triangulated subcategories
stable under truncations is stable under truncations. -/
instance hasInducedTStructure_iInf {I : Sort*} (P : I → ObjectProperty C)
    [∀ i, (P i).IsTriangulated] [∀ i, (P i).IsClosedUnderIsomorphisms]
    (t : TStructure C) [∀ i, (P i).HasInducedTStructure t] :
    (⨅ i, P i).HasInducedTStructure t where
  exists_triangle_zero_one X hX := by
    have h (i : I) := (P i).mem_of_hasInducedTStructure t _
      (t.triangleLEGE_distinguished 0 1 rfl X) 0 1 rfl (by dsimp; infer_instance)
      (iInf_le P i X hX) (by dsimp; infer_instance)
    refine ⟨_, _, inferInstance, inferInstance, _, _, _,
      t.triangleLEGE_distinguished 0 1 rfl X, ?_⟩
    simp only [isoClosure_eq_self, iInf_apply, iInf_Prop_eq]
    exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩

/-- A t-exact functor pulls back a strictly full triangulated subcategory
with induced t-structure to one with induced t-structure. -/
theorem hasInducedTStructure_inverseImage {D : Type*} [Category* D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D] (P : ObjectProperty D) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (t : TStructure C) (u : TStructure D) [F.TExact t u] [P.HasInducedTStructure u] :
    (P.inverseImage F).HasInducedTStructure t where
  exists_triangle_zero_one X hX := by
    have hT := t.triangleLEGE_distinguished 0 1 rfl X
    have h := P.mem_of_hasInducedTStructure u _ (F.map_distinguished _ hT) 0 1 rfl
      (F.isLE_obj t u ((t.truncLE 0).obj X) 0) hX
      (F.isGE_obj t u ((t.truncGE 1).obj X) 1)
    exact ⟨_, _, inferInstance, inferInstance, _, _, _, hT,
      (P.inverseImage F).le_isoClosure _ h.1, (P.inverseImage F).le_isoClosure _ h.2⟩

end ObjectProperty

end CategoryTheory
