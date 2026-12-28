/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Window.Character
public import QPainleve.ToricQConnection.Filtration.Sheaf.Diagram.Window.Comparison

/-! # Base change of the character on a window line -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Diagram

open Filtered

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type*} {D : Type*} [Fintype I]
    (E : Diagram A I D) (w : D → I → ℤ) (d : I → ℤ) (e : ℤ)
    (t : I → ℤ) (ht : e - t ⬝ᵥ d = 1) {X Y : C}

local notation "B" => E.baseChange w d e

/-- Scalar automorphisms pull back along the map on global units. -/
@[simp] theorem mapAut_labelledScalars (f : X ⟶ Y) (V : E.Fibre w d e Y)
    (u : Γ(S.obj Y, ⊤)ˣ) :
    (B f).mapAut V (labelledScalars _ V u) =
      labelledScalars _ ((B f).obj V) (Units.map (S.map f).appTop.hom.toMonoidHom u) := by
  apply Aut.ext
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply Mod.Labelled.hom_ext
  apply Iso.ext
  apply Mod.hom_ext
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
  change (pullback (S.map f)).map (labelledScalars _ V u).asIso.hom.hom.iso.hom.hom = _
  rw [labelledScalars_hom, labelledScalars_hom]
  exact pullback_map_globalSectionsSmul _ _ _

include ht in
/-- The window character pulls back as a global unit along any change of
scheme and any compatible change of algebra. -/
theorem windowCharacter_map (f : X ⟶ Y) (V : E.Fibre w d e Y) (a : Aut V) :
    windowCharacter ((B f).obj V) t ht ((B f).mapAut V a) =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter V t ht a) := by
  let _ := window_invertible ((B f).obj V) t ht
  let h : e - t ⬝ᵥ d ≠ 0 := by omega
  let α := E.windowBaseChange w d e t h f V
  apply Units.ext
  apply globalSectionsSmul_injective (window ((B f).obj V) t : (S.obj X).Modules)
  apply (cancel_mono α.hom).mp
  change _ ≫ _ = globalSectionsSmul _ ((S.map f).appTop ↑(windowCharacter V t ht a)) ≫ _
  erw [windowCharacter_spec, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    globalSectionsSmul_naturality, ← pullback_map_globalSectionsSmul,
    windowCharacter_spec]
  exact E.windowBaseChange_naturality w d e t h f a.asIso.hom

include ht in
/-- Character comparison for a general arrow of the total category.
The fibre isomorphism can change both the action and all the steps. -/
theorem windowCharacter_transport (f : X ⟶ Y)
    {V : E.Fibre w d e X} {W : E.Fibre w d e Y} (a : V ⟶ (B f).obj W)
    (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ (B f).map y.asIso.hom) :
    windowCharacter V t ht x =
      Units.map (S.map f).appTop.hom.toMonoidHom (windowCharacter W t ht y) := by
  rw [← E.windowCharacter_map w d e t ht f W y]
  exact windowCharacter_eq_of_intertwines V t ht a x _ h

end AlgebraicGeometry.Scheme.Modules.Filtration.Diagram
