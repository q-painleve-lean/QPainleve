/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.TwoFiberProduct.MapRight
public import TauCeti.CategoryTheory.Sites.Descent.LocalImage

/-! # Local essential surjectivity after a change of parameters -/

public section

open CategoryTheory Opposite Bicategory Limits
open CategoryTheory.Pseudofunctor.StrongTrans

universe u v w z

namespace TauCeti.Stack.twoFiberProduct

variable {C : Type u} [Category.{v} C]
    {F G G' H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, max z w}}
    (α : F ⟶ H) {β' : G' ⟶ H} {β : G ⟶ H} (κ : G' ⟶ G) (e : β' ≅ κ ≫ β)
    {J : GrothendieckTopology C}

/-- Changing the right factor by a locally essentially surjective map gives
a locally essentially surjective comparison of 2-fibre products. -/
theorem isLocallyEssSurj_mapRight [κ.IsLocallyEssSurj J] :
    (mapRight α κ e).IsLocallyEssSurj J := by
  have := isLocallyEssSurj_of_essSurj (J := J) (mapRightToPullback α κ e)
    fun _ ↦ by infer_instance
  have := isLocallyEssSurj_of_iso (J := J) (mapRightToPullbackCompSnd α κ e)
  let E := equivalenceOfIsEquivalence (swap α β)
  have : E.inv.IsLocallyEssSurj J :=
    isLocallyEssSurj_of_essSurj _ fun _ ↦ (E.isEquivalence_inv_app _).essSurj
  exact isLocallyEssSurj_of_iso (J := J)
    (α_ (mapRight α κ e) (swap α β) E.inv ≪≫
      whiskerLeftIso _ E.unit.symm ≪≫ ρ_ _)

end TauCeti.Stack.twoFiberProduct
