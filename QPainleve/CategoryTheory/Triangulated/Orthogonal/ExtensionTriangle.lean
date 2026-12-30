/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic

/-!
# The category of orthogonal decomposition triangles

In a semiorthogonal pair the projection to the middle vertex is an
equivalence onto the extension product. This makes the outer terms and
the boundary functorial without a functorial cone on arbitrary arrows.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    (P Q : ObjectProperty C)

/-- Distinguished triangles with prescribed outer terms. -/
def extensionTriangles : ObjectProperty (Triangle C) :=
  fun T ↦ T ∈ distTriang _ ∧ P T.obj₁ ∧ Q T.obj₃

@[simp] theorem extensionTriangles_iff (T : Triangle C) :
    P.extensionTriangles Q T ↔ T ∈ distTriang _ ∧ P T.obj₁ ∧ Q T.obj₃ := Iff.rfl

/-- The middle vertex, with its presentation as an extension forgotten. -/
@[expose, simps!]
def extensionTrianglesMiddle :
    (P.extensionTriangles Q).FullSubcategory ⥤ (P.extensionProduct Q).FullSubcategory :=
  (P.extensionProduct Q).lift ((P.extensionTriangles Q).ι ⋙ Triangle.π₂) fun T ↦
    have ht := (extensionTriangles_iff _ _ _).mp T.property
    (extensionProduct_iff _ _ _).mpr ⟨T.obj.obj₁, T.obj.obj₃, T.obj.mor₁, T.obj.mor₂,
      T.obj.mor₃, ht.1, ht.2⟩

/-- An extension admits a presenting triangle with the specified middle object,
even when the property imposed on that object is not closed under isomorphism. -/
theorem exists_extensionTriangles_obj₂_eq {X : C} (hX : P.extensionProduct Q X) :
    ∃ T : (P.extensionTriangles Q).FullSubcategory, T.obj.obj₂ = X := by
  obtain ⟨Y, Z, f, g, h, hT, hY, hZ⟩ := (extensionProduct_iff _ _ _).mp hX
  exact ⟨⟨Triangle.mk f g h, hT, hY, hZ⟩, rfl⟩

instance : (P.extensionTrianglesMiddle Q).EssSurj where
  mem_essImage X := by
    obtain ⟨T, h⟩ := exists_extensionTriangles_obj₂_eq P Q X.property
    exact ⟨T, ⟨(P.extensionProduct Q).isoMk (eqToIso h)⟩⟩

variable {P Q} [P.IsStableUnderShiftBy (1 : ℤ)] (ho : Q ≤ P.rightOrthogonal)

include ho in
/-- Each arrow of middle terms extends uniquely to the given presentations. -/
theorem bijective_extensionTrianglesMiddle_map
    (T U : (P.extensionTriangles Q).FullSubcategory) :
    Function.Bijective ((P.extensionTrianglesMiddle Q).map : (T ⟶ U) → _) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro f
  have ht := (extensionTriangles_iff _ _ _).mp T.property
  have hu' := (extensionTriangles_iff _ _ _).mp U.property
  obtain ⟨φ, hφ, hu⟩ := existsUnique_triangle_map_of_le_rightOrthogonal ho
    ht.1 hu'.1 ht.2.1 hu'.2.2 f.hom
  exact ⟨homMk φ, by ext; exact hφ, fun ψ hψ ↦ by
    apply ObjectProperty.hom_ext
    exact hu _ (congrArg (fun z ↦ z.hom) hψ)⟩

include ho in
/-- Projection to the middle term is an equivalence for a semiorthogonal pair. -/
theorem isEquivalence_extensionTrianglesMiddle :
    (P.extensionTrianglesMiddle Q).IsEquivalence where
  faithful := ⟨fun {T U} ↦ (bijective_extensionTrianglesMiddle_map ho T U).injective⟩
  full := ⟨fun {T U} ↦ (bijective_extensionTrianglesMiddle_map ho T U).surjective⟩

/-- Decomposition triangles are equivalent to their middle objects. -/
def extensionTrianglesEquivalence :
    (P.extensionTriangles Q).FullSubcategory ≌ (P.extensionProduct Q).FullSubcategory :=
  have := isEquivalence_extensionTrianglesMiddle ho
  (P.extensionTrianglesMiddle Q).asEquivalence

@[simp] theorem extensionTrianglesEquivalence_functor :
    (extensionTrianglesEquivalence ho).functor = P.extensionTrianglesMiddle Q := (rfl)

variable {J : Type*} [Category* J] {X : J ⥤ C}
    (hX : ∀ j, (P.extensionProduct Q) (X.obj j))

/-- Lift an entire diagram of middle terms to a diagram of distinguished triangles. -/
def extensionTriangleDiagram (h : Q ≤ P.rightOrthogonal)
    (hx : ∀ j, (P.extensionProduct Q) (X.obj j)) : J ⥤ Triangle C :=
  (P.extensionProduct Q).lift X hx ⋙
    (extensionTrianglesEquivalence h).inverse ⋙ (P.extensionTriangles Q).ι

theorem extensionTriangleDiagram_mem (j : J) :
    P.extensionTriangles Q ((extensionTriangleDiagram ho hX).obj j) :=
  ((extensionTrianglesEquivalence ho).inverse.obj
    (((P.extensionProduct Q).lift X hX).obj j)).property

/-- The middle terms recover the original diagram, naturally in its index. -/
def extensionTriangleDiagramIso :
    extensionTriangleDiagram ho hX ⋙ Triangle.π₂ ≅ X :=
  Functor.isoWhiskerLeft ((P.extensionProduct Q).lift X hX)
    (Functor.isoWhiskerRight (extensionTrianglesEquivalence ho).counitIso (P.extensionProduct Q).ι)

/-- On decomposition triangles the middle vertex is fully faithful even with codomain C. -/
def fullyFaithfulExtensionTrianglesMiddleToAmbient :
    ((P.extensionTriangles Q).ι ⋙ Triangle.π₂).FullyFaithful :=
  (extensionTrianglesEquivalence ho).fullyFaithfulFunctor.comp (P.extensionProduct Q).fullyFaithfulι

variable {T U : J ⥤ Triangle C} (hT : ∀ j, P.extensionTriangles Q (T.obj j))
    (hU : ∀ j, P.extensionTriangles Q (U.obj j))

include ho hT hU

/-- A natural transformation on middle vertices extends uniquely to the triangles. -/
theorem existsUnique_extensionTriangles_map (α : T ⋙ Triangle.π₂ ⟶ U ⋙ Triangle.π₂) :
    ∃! φ : T ⟶ U, Functor.whiskerRight φ Triangle.π₂ = α := by
  let A := (P.extensionTriangles Q).lift T hT
  let B := (P.extensionTriangles Q).lift U hU
  apply (Function.bijective_iff_existsUnique (fun φ : T ⟶ U ↦
    Functor.whiskerRight φ Triangle.π₂)).mp _ α
  apply (Function.Bijective.of_comp_iff _
    (((P.extensionTriangles Q).fullyFaithfulι.whiskeringRight J).homEquiv
      (X := A) (Y := B)).bijective).mp
  exact (((fullyFaithfulExtensionTrianglesMiddleToAmbient ho).whiskeringRight J).homEquiv
    (X := A) (Y := B)).bijective

/-- An isomorphism on middle vertices lifts uniquely to an isomorphism of diagrams. -/
theorem existsUnique_extensionTriangles_iso (e : T ⋙ Triangle.π₂ ≅ U ⋙ Triangle.π₂) :
    ∃! φ : T ≅ U, Functor.isoWhiskerRight φ Triangle.π₂ = e := by
  let A := (P.extensionTriangles Q).lift T hT
  let B := (P.extensionTriangles Q).lift U hU
  apply (Function.bijective_iff_existsUnique (fun φ : T ≅ U ↦
    Functor.isoWhiskerRight φ Triangle.π₂)).mp _ e
  apply (Function.Bijective.of_comp_iff _
    (((P.extensionTriangles Q).fullyFaithfulι.whiskeringRight J).isoEquiv
      (X := A) (Y := B)).bijective).mp
  exact (((fullyFaithfulExtensionTrianglesMiddleToAmbient ho).whiskeringRight J).isoEquiv
    (X := A) (Y := B)).bijective

end CategoryTheory.ObjectProperty
