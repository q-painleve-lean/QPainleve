/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Character.Basic
import TauCeti.CategoryTheory.Endomorphism
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Comparison

/-! # Characters of preserved line windows -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted
open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.PreservesWindow

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    {P : (A.labelled I G).ObjectProperty} [P.IsClosedUnderMapObj]
    {t : I → G} (hw : PreservesWindow P t) {X Y : C}

local notation "F" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)
local notation "B" => windowTransition P

open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

include hw in
/-- The comparison for a preserved window transports invertibility along the pullback. -/
theorem window_invertible_map (f : X ⟶ Y) (V : F Y)
    (hV : isInvertible (S.obj Y) (window V t)) :
    isInvertible (S.obj X) (window ((B f).obj V) t) := by
  let _ := hV
  exact (isInvertible (S.obj X)).prop_of_iso
    (hw.comparison f V).symm
    (inferInstanceAs (isInvertible (S.obj X) ((pullback (S.map f)).obj (window V t))))

include hw in
/-- The window character pulls back as a global unit along any change of
scheme and any compatible change of algebra. The target invertibility proof
can be inferred from the character or supplied by `window_invertible_map`. -/
theorem windowCharacter_map (f : X ⟶ Y) (V : F Y)
    (hV : isInvertible (S.obj Y) (window V t))
    {hX : isInvertible (S.obj X) (window ((B f).obj V) t)} (a : Aut V) :
    windowCharacter ((B f).obj V) t hX ((B f).mapAut V a) =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter V t hV a) := by
  let α := hw.comparison f V
  apply Units.ext
  apply globalSectionsSmul_injective (window ((B f).obj V) t : (S.obj X).Modules)
  apply (cancel_mono α.hom).mp
  change _ ≫ _ = globalSectionsSmul _ ((S.map f).appTop ↑(windowCharacter V t hV a)) ≫ _
  erw [windowCharacter_spec, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    globalSectionsSmul_naturality, ← pullback_map_globalSectionsSmul,
    windowCharacter_spec]
  exact hw.comparison_naturality f a.asIso.hom

include hw in
/-- Character comparison for a general arrow of the total category.
The fibre isomorphism can change both the action and all the steps. -/
theorem windowCharacter_transport (f : X ⟶ Y)
    {V : F X} {W : F Y}
    (hV : isInvertible (S.obj X) (window V t)) (hW : isInvertible (S.obj Y) (window W t))
    (a : V ⟶ (B f).obj W)
    (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ (B f).map y.asIso.hom) :
    windowCharacter V t hV x =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter W t hW y) := by
  have hX := hw.window_invertible_map f W hW
  rw [← hw.windowCharacter_map f W hW (hX := hX) y]
  exact windowCharacter_eq_of_intertwines V t hV hX a x _ h

end AlgebraicGeometry.Scheme.Modules.Filtration.PreservesWindow
