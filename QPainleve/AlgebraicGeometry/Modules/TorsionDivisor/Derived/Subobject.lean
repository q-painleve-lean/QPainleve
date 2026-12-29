/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Weight
public import TauCeti.CategoryTheory.Triangulated.TStructure.Heart.Basic
import QPainleve.CategoryTheory.Functor.Monomorphism
import QPainleve.CategoryTheory.ObjectProperty.Diagram.Zero

/-! # Positivity of weight for subobjects of an ordinary diagram -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u v₃

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J : Type*} [Category* J] {k : Type u} [Field k]
    (w : J)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} k)} [P.ι.PreservesMonomorphisms]
    (Y : P.FullSubcategory)
    {X : Scheme.{u}} [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (.of k))] [HasDerivedCategory.{v₃} X.Modules]
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    {v : Triangulated.TStructure D.FullSubcategory}
    (E : P.FullSubcategory ≌ v.heart.FullSubcategory)
    {H : LineBundleClass X} {d : ℤ}

local notation "K " A:arg => ObjectProperty.FullSubcategory.obj
  (ObjectProperty.FullSubcategory.obj (E.functor.obj A))
local notation "r " A:arg => derivedWeightedEulerChar k H d A

variable [IsNoetherian X]

/-- Positivity on nonzero vertex values implies positivity on nonzero
subobjects of an object whose vertices all inject into that vertex. -/
theorem derivedWeightedEulerChar_pos_of_mono
    (hi : ∀ a : J, ∃ g : a ⟶ w, Mono (Y.obj.map g))
    (hw : ∀ A : P.FullSubcategory, ¬IsZero (A.obj.obj w) → 0 < r (K A)) :
    ∀ ⦃L : v.heart.FullSubcategory⦄ (f : L ⟶ E.functor.obj Y), Mono f →
      ¬IsZero L.obj.obj → 0 < r L.obj.obj := by
  refine (E.functor.forall_mono_iff_of_isEquivalence Y
    (fun L ↦ ¬IsZero L.obj.obj → 0 < r L.obj.obj) ?_).mp ?_
  · intro A B e ha hb
    let i : A.obj.obj ≅ B.obj.obj := D.ι.mapIso (v.heart.ι.mapIso e)
    rw [← derivedWeightedEulerChar_eq_of_iso k H d i]
    exact ha fun h ↦ hb (h.of_iso i.symm)
  · intro A f hf ha
    apply hw A
    intro hz
    have h := (ObjectProperty.FullSubcategory.isZero_iff_isZero_obj_of_mono f w hi).mpr hz
    exact ha ((E.functor ⋙ v.heart.ι ⋙ D.ι).map_isZero h)

end CategoryTheory.ObjectProperty.FullSubcategory
