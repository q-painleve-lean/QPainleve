/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition
public import QPainleve.CategoryTheory.Bicategory.Functor.TwoFiberProduct.MapRight

/-! # Relative gerbes after changing the parameter space

For a triangle `G' ⟶ G ⟶ H` commuting up to isomorphism, the map
`F ×[H] G' ⟶ F ×[H] G` inherits local lifting of objects and of isomorphisms.
Neither the map `F ⟶ H` nor the fibres of the four pseudofunctors need satisfy
a descent or a thinness condition.
-/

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

/-- A relative gerbe over a parameter space remains a relative gerbe
after any change of parameters by a 2-fibre product. -/
theorem isRelativeGerbe_mapRight [κ.IsRelativeGerbe J] :
    (mapRight α κ e).IsRelativeGerbe J := by
  have := isRelativeGerbe_twoFiberProduct_snd (J := J) κ (fst β α)
  have := (isRelativeGerbe_comp_iff_left (mapRightToPullback α κ e) (snd κ (fst β α))
    (J := J) fun _ ↦ inferInstance).2 this
  exact (isRelativeGerbe_comp_iff_right (mapRight α κ e) (swap α β)
    fun _ ↦ inferInstance).1 (isRelativeGerbe_of_iso (mapRightToPullbackCompSnd α κ e))

end TauCeti.Stack.twoFiberProduct
