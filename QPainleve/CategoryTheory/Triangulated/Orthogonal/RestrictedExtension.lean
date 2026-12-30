/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.ExtensionTriangle
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

/-! # Restriction of a semiorthogonal decomposition to a full subcategory -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {P Q S : ObjectProperty C} {W : ObjectProperty (Triangle C)}
    (hw : ∀ T, W T ↔ P.extensionTriangles Q T ∧ S T.obj₂)

/-- The middle vertex, restricted by a condition on an extension triangle
which is equivalent to a condition on its middle term. -/
def restrictedExtensionMiddle : W.FullSubcategory ⥤ S.FullSubcategory :=
  S.lift (W.ι ⋙ Triangle.π₂) fun T ↦ ((hw _).mp T.property).2

@[simp] theorem restrictedExtensionMiddle_comp_ι :
    restrictedExtensionMiddle hw ⋙ S.ι = W.ι ⋙ Triangle.π₂ := by rfl

@[simp] theorem restrictedExtensionMiddle_obj_obj (T : W.FullSubcategory) :
    ((restrictedExtensionMiddle hw).obj T).obj = T.obj.obj₂ := by rfl

@[simp] theorem restrictedExtensionMiddle_map_hom {T U : W.FullSubcategory} (f : T ⟶ U) :
    ((restrictedExtensionMiddle hw).map f).hom =
      eqToHom (restrictedExtensionMiddle_obj_obj hw T) ≫ f.hom.hom₂ ≫
        eqToHom (restrictedExtensionMiddle_obj_obj hw U).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq (restrictedExtensionMiddle_comp_ι hw) f
    (restrictedExtensionMiddle_obj_obj hw T) (restrictedExtensionMiddle_obj_obj hw U)

variable [P.IsStableUnderShiftBy (1 : ℤ)] (ho : Q ≤ P.rightOrthogonal)

/-- Restricting the extension equivalence preserves full faithfulness even
if some objects of the target have no decomposition. -/
def fullyFaithfulRestrictedExtensionMiddle : (restrictedExtensionMiddle hw).FullyFaithful :=
  have h : W ≤ P.extensionTriangles Q := fun _ hT ↦ ((hw _).mp hT).1
  Functor.FullyFaithful.ofCompFaithful (G := S.ι)
      ((fullyFaithfulιOfLE h).comp (fullyFaithfulExtensionTrianglesMiddleToAmbient ho))

include ho in
/-- Essential surjectivity requires a decomposition only for the selected objects. -/
theorem isEquivalence_restrictedExtensionMiddle_iff :
    (restrictedExtensionMiddle hw).IsEquivalence ↔ S ≤ P.extensionProduct Q := by
  constructor
  · intro h X hx
    let x : S.FullSubcategory := ⟨X, hx⟩
    let F := restrictedExtensionMiddle hw
    let U := F.objPreimage x
    have hu := ((hw _).mp U.property).1
    apply (P.extensionProduct Q).prop_of_iso (S.ι.mapIso (F.objObjPreimageIso x))
    exact ((P.extensionTrianglesMiddle Q).obj ⟨U.obj, hu⟩).property
  intro hs
  let e := fullyFaithfulRestrictedExtensionMiddle hw ho
  have := e.full
  have := e.faithful
  refine ⟨inferInstance, inferInstance, ⟨fun X ↦ ?_⟩⟩
  obtain ⟨A, B, f, g, δ, hT, hA, hB⟩ := (extensionProduct_iff _ _ _).mp (hs _ X.property)
  exact ⟨⟨Triangle.mk f g δ, (hw _).mpr ⟨(extensionTriangles_iff _ _ _).mpr
    ⟨hT, hA, hB⟩, X.property⟩⟩,
    ⟨S.isoMk (Iso.refl _)⟩⟩

end CategoryTheory.ObjectProperty
