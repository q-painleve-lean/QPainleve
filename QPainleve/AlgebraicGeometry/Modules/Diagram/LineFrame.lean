/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.UnitLine
public import QPainleve.CategoryTheory.Limits.CategoricalPullback.CostructuredArrow
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-! # Relative trivializations of a line on a family -/

public noncomputable section

open CategoryTheory Bicategory MonoidalCategory TauCeti.AlgebraicGeometry TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {J K : Type*} [Category* J] [Category* K] {X : J ⥤ Scheme.{u}}
    {Y : K ⥤ J} {F : LocallyDiscrete Kᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (L : F ⟶ Y.op.toPseudofunctor.comp (linesOn X).fullsubcategory.core)

local notation "p" => Y.op.toPseudofunctor.whiskerLeft (unitLine X)
local notation "i'" i:arg => LocallyDiscrete.mk (Y.op.obj (LocallyDiscrete.as i))
local notation "𝓛" i:arg => Core
  (InvertibleSheaf (X.obj (Y.obj (Opposite.unop (LocallyDiscrete.as i)))))

/-- The family of objects equipped with a trivialization of their line, over
a change of indexing category. -/
abbrev lineFrames := twoFiberProduct.{u+1,u} L (p)

namespace lineFrames

local notation "E" => lineFrames L

/-- Compute a fibre using any chosen model for the line functor on that fibre. -/
def fiberEquivalence (i : LocallyDiscrete Kᵒᵖ) {G : F.obj i ⥤ 𝓛 i}
    (e : G ≅ (L.app i).toFunctor) :
    (E).obj i ≌ CostructuredArrow G (𝟙_ (𝓛 i)) :=
  Limits.CategoricalPullback.equivCostructuredArrow (D := 𝓛 i)
    (P := terminal.{u+1,u}.obj (i' i)) e
    (eqToIso (unitLine_app_toFunctor X (i' i))) default
    (fun x ↦ eqToIso (Subsingleton.elim x default)) (fun _ _ ↦ inferInstance)

variable {i j : LocallyDiscrete Kᵒᵖ}

/-- The chosen trivialization, with target the tensor unit in the test fibre. -/
def trivialization (M : (E).obj i) :
    (L.app i).toFunctor.obj M.fst ≅ 𝟙_ (𝓛 i) :=
  M.iso ≪≫ eqToIso (unitLine_app_obj X (i' i) M.snd)

theorem trivialization_hom (M : (E).obj i) :
    (trivialization L M).hom = M.iso.hom ≫ eqToHom (unitLine_app_obj X (i' i) M.snd) := by
  rfl

theorem trivialization_inv (M : (E).obj i) :
    (trivialization L M).inv = eqToHom (unitLine_app_obj X (i' i) M.snd).symm ≫ M.iso.inv := by
  rfl

/-- Arrows preserve the chosen frame. -/
@[reassoc, simp]
theorem map_trivialization_hom {M N : (E).obj i} (f : M ⟶ N) :
    (L.app i).toFunctor.map f.fst ≫ (trivialization L N).hom = (trivialization L M).hom := by
  rw [trivialization_hom, trivialization_hom]
  refine (f.w_assoc _).trans (congrArg (M.iso.hom ≫ ·) ?_)
  have h := unitLine_app_toFunctor X (i' i)
  have w := (eqToHom h).naturality (show (M.snd : terminal.obj (i' i)) ⟶ N.snd from f.snd)
  erw [eqToHom_app, eqToHom_app] at w
  exact w.trans (Category.comp_id _)

/-- The inverse frame is natural in morphisms of framed objects. -/
@[reassoc, simp]
theorem trivialization_inv_map {M N : (E).obj i} (f : M ⟶ N) :
    (trivialization L M).inv ≫ (L.app i).toFunctor.map f.fst = (trivialization L N).inv := by
  erw [Iso.inv_comp_eq, Iso.eq_comp_inv, map_trivialization_hom]

local notation "D" => Y.op.toPseudofunctor.comp
  (Pseudofunctor.core (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn X)))

private lemma cancel_transport {C : Type*} [Category* C] {A B D₁ D₂ U V : C}
    (f : A ⟶ B) (g : B ⟶ D₁) (h : D₁ ⟶ D₂) (l : D₂ ⟶ U) (w : V = U) :
    (f ≫ g ≫ h ≫ l ≫ eqToHom w.symm) ≫ eqToHom w = f ≫ (g ≫ h) ≫ l := by
  simp

/-- The pullback frame is obtained by pulling back the trivialization between the
naturality comparison for the line and the inverse unit comparison. -/
@[simp↓] theorem trivialization_map_hom (a : i ⟶ j) (M : (E).obj i) :
    (trivialization L (((E).map a).toFunctor.obj M)).hom =
      (L.naturality a).hom.toNatTrans.app M.fst ≫
        ((D).map a).toFunctor.map (trivialization L M).hom ≫
          (Core.isoMk (Functor.Monoidal.εIso (InvertibleSheaf.pullback
            (X.map (Y.map a.as.unop))))).inv := by
  rw [trivialization_hom, trivialization_hom, twoFiberProduct.map_obj_iso']
  erw [twoFiberProduct.mapIso_hom, unitLine_naturality_inv_app]
  erw [Functor.map_comp, eqToHom_map]
  exact cancel_transport _ _ _ _ _

/-- The inverse trivialization pulls back using the forward unit comparison. -/
@[simp↓] theorem trivialization_map_inv (a : i ⟶ j) (M : (E).obj i) :
    (trivialization L (((E).map a).toFunctor.obj M)).inv =
      (Core.isoMk (Functor.Monoidal.εIso (InvertibleSheaf.pullback
        (X.map (Y.map a.as.unop))))).hom ≫
        ((D).map a).toFunctor.map (trivialization L M).inv ≫
          (L.naturality a).inv.toNatTrans.app M.fst := by
  let e := (Cat.Hom.toNatIso (L.naturality a)).app M.fst ≪≫
    ((D).map a).toFunctor.mapIso (trivialization L M) ≪≫
      (Core.isoMk (Functor.Monoidal.εIso (InvertibleSheaf.pullback
        (X.map (Y.map a.as.unop))))).symm
  exact ((Iso.inv_eq_inv _ e).mpr (trivialization_map_hom L a M)).trans (Category.assoc _ _ _)

section

variable (i : LocallyDiscrete Kᵒᵖ)
    {G : F.obj i ⥤ Core (InvertibleSheaf (X.obj (Y.obj i.as.unop)))}
    (e : G ≅ (L.app i).toFunctor)

local notation "φ" => fiberEquivalence L i e

open Limits.CategoricalPullback

local notation "t" => eqToIso (unitLine_app_toFunctor X (i' i))

@[simp] theorem fiberEquivalence_functor_obj_left (M : (E).obj i) :
    ((φ).functor.obj M).left = M.fst :=
  equivCostructuredArrow_functor_obj_left e (t) _ _ _ M

/-- In a chosen model of the line, the frame is the trivialization
precomposed with the comparison to the actual line. -/
@[simp] theorem fiberEquivalence_functor_obj_hom (M : (E).obj i) :
    ((φ).functor.obj M).hom =
      eqToHom (congrArg G.obj (fiberEquivalence_functor_obj_left L i e M)) ≫
        e.hom.app M.fst ≫ (trivialization L M).hom := by
  unfold fiberEquivalence
  erw [equivCostructuredArrow_functor_obj_hom, eqToIso.hom, eqToHom_app]
  rfl

@[simp] theorem fiberEquivalence_functor_map_left {M N : (E).obj i} (f : M ⟶ N) :
    ((φ).functor.map f).left =
      eqToHom (fiberEquivalence_functor_obj_left L i e M) ≫ f.fst ≫
        eqToHom (fiberEquivalence_functor_obj_left L i e N).symm :=
  equivCostructuredArrow_functor_map_left e (t) _ _ _ f

@[simp] theorem fiberEquivalence_inverse_obj_fst (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    ((φ).inverse.obj M).fst = M.left :=
  equivCostructuredArrow_inverse_obj_fst e (t) _ _ _ M

private lemma comp_transports {C : Type*} [Category* C] {A B D₁ D₂ U V : C}
    (f : A ⟶ B) (g : B ⟶ D₁) (h : D₁ ⟶ D₂) (w : D₂ = U) (x : U = V) (y : V = D₂) :
    (f ≫ g ≫ h ≫ eqToHom w ≫ eqToHom x) ≫ eqToHom y = f ≫ g ≫ h := by
  simp

/-- Returning from a model of the line transports its frame along the
inverse comparison. -/
@[simp] theorem trivialization_inverse_obj_hom (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    (trivialization L ((φ).inverse.obj M)).hom =
      eqToHom (congrArg (L.app i).toFunctor.obj (fiberEquivalence_inverse_obj_fst L i e M)) ≫
        e.inv.app M.left ≫ M.hom := by
  rw [trivialization_hom]
  unfold fiberEquivalence
  erw [equivCostructuredArrow_inverse_obj_iso_hom e (t), eqToIso.inv, eqToHom_app]
  exact comp_transports _ _ _ _ _ _

@[simp] theorem trivialization_inverse_obj_inv (M : CostructuredArrow G (𝟙_ (𝓛 i))) :
    (trivialization L ((φ).inverse.obj M)).inv =
      inv M.hom ≫ e.hom.app M.left ≫
        eqToHom (congrArg (L.app i).toFunctor.obj
          (fiberEquivalence_inverse_obj_fst L i e M)).symm := by
  let m := asIso M.hom
  let a := eqToIso (congrArg (L.app i).toFunctor.obj (fiberEquivalence_inverse_obj_fst L i e M)) ≪≫
    (e.app M.left).symm ≪≫ m
  exact ((Iso.inv_eq_inv _ a).mpr (trivialization_inverse_obj_hom L i e M)).trans
    (Category.assoc _ _ _)

@[simp] theorem fiberEquivalence_inverse_map_fst {M N : CostructuredArrow G (𝟙_ (𝓛 i))}
    (f : M ⟶ N) :
    ((φ).inverse.map f).fst =
      eqToHom (fiberEquivalence_inverse_obj_fst L i e M) ≫ f.left ≫
        eqToHom (fiberEquivalence_inverse_obj_fst L i e N).symm :=
  equivCostructuredArrow_inverse_map_fst e (t) _ _ _ f

end

end lineFrames

end AlgebraicGeometry.Scheme.Modules
