/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Functor.Basic
public import TauCeti.CategoryTheory.Sites.Descent.LocallyFullyFaithful

/-! # Injectivity on morphisms after extension along a locally fully faithful map -/

public section

open CategoryTheory Opposite Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe v' u'

variable {C : Type*} [Category* C] {F G P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ P) (J : GrothendieckTopology C) (ψ : F ⟶ G)

/-- Local faithfulness transfers along an invertible modification. -/
theorem IsLocallyFaithful.of_iso {α β : F ⟶ G} (e : α ≅ β) [α.IsLocallyFaithful J] :
    β.IsLocallyFaithful J where
  exists_covering_map_eq {U M N} f g h := by
    refine IsLocallyFaithful.exists_covering_map_eq (η := α) (J := J) f g ?_
    exact (Functor.map_eq_map_iff_of_iso (Cat.Hom.toNatIso (isoApp e ⟨op U⟩))).mpr h

variable [η.IsLocallyFull J] [η.IsLocallyFaithful J] [P.IsPrestack J] [G.IsPrestack J]

/-- Equality of extensions can be tested on a common refinement of two covers
of local lifts. Only the map used for lifting needs to be locally full. -/
theorem liftHom_injective [ψ.IsLocallyFaithful J] {U : C} (M N : F.obj ⟨op U⟩) :
    Function.Injective (η.liftHom J ψ (M := M) (N := N)) := by
  intro z z' e
  obtain ⟨R, hR, h⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z
  obtain ⟨R', hR', h'⟩ := IsLocallyFull.exists_covering_lift (η := η) (J := J) z'
  refine IsPrestack.hom_ext (J.intersection_covering hR hR') fun V f ⟨hf, hf'⟩ ↦ ?_
  obtain ⟨y, hy⟩ := h f hf
  obtain ⟨y', hy'⟩ := h' f hf'
  rw [← hy, ← hy']
  apply ψ.mapPullHom_eq_of_mapPullHom_eq J η
  rw [← η.map_liftHom J ψ z f y hy, ← η.map_liftHom J ψ z' f y' hy', e]

end CategoryTheory.Pseudofunctor.StrongTrans
