/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Moduli

/-! # Relative gerbes whose target classes already form a sheaf -/

public noncomputable section

open CategoryTheory Opposite Bicategory

universe u v w z

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (η : F ⟶ G) (J : GrothendieckTopology C) [HasWeakSheafify J (Type z)]
    [η.IsRelativeGerbe J] (h : Presheaf.IsSheaf J G.moduliFunctor)

/-- If target classes form a sheaf, a relative gerbe presents it as the
sheafification of the source classes. -/
def moduliSheafIsoOfIsSheaf : F.moduliSheaf J ≅ (⟨G.moduliFunctor, h⟩ : Sheaf J (Type z)) :=
  let φ : F.moduliSheaf J ⟶ (⟨G.moduliFunctor, h⟩ : Sheaf J (Type z)) :=
    ObjectProperty.homMk (sheafifyLift J η.moduliFunctorMap h)
  -- The type-valued criterion works even when the site is larger than the fibres.
  have : IsIso φ :=
    (J.W_sheafToPresheaf_map_iff_isIso _).1 <| J.W.of_precomp _ _ (J.W_toSheafify _) <| by
      rw [ObjectProperty.ι_map, ObjectProperty.homMk_hom, toSheafify_sheafifyLift]
      exact J.W_of_isLocallyBijective_type _
  asIso φ

/-- The comparison extends the induced map of presheaves of classes. -/
@[simp]
theorem toSheafify_moduliSheafIsoOfIsSheaf_hom_hom :
    toSheafify J F.moduliFunctor ≫ (η.moduliSheafIsoOfIsSheaf J h).hom.hom =
      η.moduliFunctorMap :=
  toSheafify_sheafifyLift J η.moduliFunctorMap h

/-- On representatives the comparison applies the relative gerbe. -/
@[simp↓]
theorem moduliSheafIsoOfIsSheaf_hom_app_toSheafify_moduliClass
    {U : Cᵒᵖ} (x : F.obj (.mk U)) :
    (η.moduliSheafIsoOfIsSheaf J h).hom.hom.app U
      ((toSheafify J F.moduliFunctor).app U (F.moduliClass x)) =
        G.moduliClass ((η.app _).toFunctor.obj x) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (η.toSheafify_moduliSheafIsoOfIsSheaf_hom_hom J h) U)
    (F.moduliClass x)).trans (η.moduliFunctorMap_app_moduliClass x)

/-- The inverse recovers the section represented by a lift. -/
@[simp↓]
theorem moduliSheafIsoOfIsSheaf_inv_app_moduliClass {U : Cᵒᵖ} (x : F.obj (.mk U)) :
    (η.moduliSheafIsoOfIsSheaf J h).inv.hom.app U
      (G.moduliClass ((η.app _).toFunctor.obj x)) =
        (toSheafify J F.moduliFunctor).app U (F.moduliClass x) := by
  rw [← η.moduliSheafIsoOfIsSheaf_hom_app_toSheafify_moduliClass J h x]
  exact ((sheafToPresheaf J _).mapIso (η.moduliSheafIsoOfIsSheaf J h)).hom_inv_id_app_apply U _

end CategoryTheory.Pseudofunctor.StrongTrans
