/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Quotient.Basic
public import QPainleve.CategoryTheory.Comma.ScalarOrbit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Character.Basic
public import TauCeti.CategoryTheory.Comma.Groupoid

/-! # The framed locus of the scalar quotient

An identification of one window with a fixed line bundle gives a fully faithful
presentation of the locus where that window is isomorphic to the line bundle.
In particular, framing against the structure sheaf only presents objects whose
selected window is trivializable on this base.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry QPainleve.ScalarAction
open CategoryTheory.Mod.Labelled.Restricted
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    (P : ObjectProperty (Mod.Labelled I G A)) (t : I → G) (L : Y.Modules)

local notation "F" => Core.functorToCore (windowFunctor (P := P) t)

/-- Identify the selected window with a specified module. -/
abbrev WindowFrame := CostructuredArrow (F) (Core.mk L)

/-- Forget the frame and retain the class modulo scalars. -/
abbrev forgetWindowFrame : WindowFrame P t L ⥤ ScalarQuotient P :=
  CostructuredArrow.proj _ _ ⋙ scalarProjection P

theorem mem_essImage_forgetWindowFrame_iff (V : P.FullSubcategory) :
    (forgetWindowFrame P t L).essImage ((scalarProjection P).obj V) ↔
      Nonempty ((window V t : Y.Modules) ≅ L) := by
  rw [forgetWindowFrame, scalarProjection, mem_essImage_proj_scalarOrbit_iff _ _ _
    (fun _ _ ↦ by infer_instance)]
  exact ⟨fun ⟨e⟩ ↦ ⟨(eqToIso (windowFunctor_obj t V)).symm ≪≫ e.hom.iso⟩,
    fun ⟨e⟩ ↦ ⟨Core.isoMk (eqToIso (windowFunctor_obj t V) ≪≫ e)⟩⟩

variable [SheafOfModules.isInvertible Y L]

private theorem normalization {V W : P.FullSubcategory}
    (b : (F).obj W ⟶ Core.mk L) (f : V ⟶ W) (e : (F).obj V ⟶ (F).obj W) :
    ∃! u, (F).map (f ≫ (labelledScalarAction P u).asIso.hom.app W) = e := by
  let i := eqToIso (windowFunctor_obj t W)
  let j := eqToIso (windowFunctor_obj t V)
  have hW := (SheafOfModules.isInvertible Y).prop_of_iso (b.iso.symm ≪≫ i)
    (by infer_instance : SheafOfModules.isInvertible Y L)
  refine (existsUnique_congr ?_).mp
    (existsUnique_scalar_normalization W t hW f (j.symm ≪≫ e.iso ≪≫ i))
  intro u
  rw [labelledScalarAction_hom_app]
  have h : ∀ {g k : (F).obj V ⟶ (F).obj W}, g = k ↔ g.iso.hom = k.iso.hom :=
    fun {_ _} ↦ ⟨by rintro rfl; rfl, Core.hom_ext⟩
  rw [h]
  change _ ↔ (windowFunctor t).map _ = _
  rw [windowFunctor_map, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp,
    ← Iso.comp_inv_eq, Category.assoc]
  rfl

instance : (forgetWindowFrame P t L).Full :=
  full_proj_scalarOrbit _ _ _ (fun _ _ ↦ by infer_instance) fun b f e ↦
    (normalization P t L b f e).exists

instance : (forgetWindowFrame P t L).Faithful :=
  faithful_proj_scalarOrbit _ _ _ (fun _ _ ↦ by infer_instance) fun b f g h ↦ by
    have hg : g = 1 := (normalization P t L b f _).unique h (by simp)
    simp [hg]

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
