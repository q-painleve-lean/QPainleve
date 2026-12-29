/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Diagram.Integer
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Evaluation

/-! # The common line at zero on diagrams of ray filtrations -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Mod.Labelled.Restricted
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{max u v}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I : Type v} {n : I → ℕ}
    (P : (A.labelled (RayIndex n) Unit).ObjectProperty) [P.IsClosedUnderMapObj]
    (h : ∀ X : C, ∀ M : (labelledPropertyAt P X).FullSubcategory,
      Window 1 (fun i ↦ filtration M.obj i 0))
    {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)
local notation "R" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

-- The component formulas compare arrows in the displayed fibres directly,
-- using the definitional source and target of this composite.
/-- The second component of the relative classification on any full
subdiagram where the zero intersection is a universal line. No information
about windows at other indices enters the construction. -/
@[expose] def intersectionLine : P.fullsubcategory ⟶ overDiagram S :=
  withLine.{u,v} P h ≫ PreservesWindow.evaluation.{u,v,0}
    (preservesWindow_windowProperty A (0 : I → ℤ) (r := 1) one_ne_zero)

local notation "Q" X:arg =>
  ObjectProperty.FullSubcategory (labelledPropertyAt (windowProperty A (0 : I → ℤ) 1) X)

/-- The selected labelled object in the fibre, with its universal line. -/
abbrev zeroStages (X : C) : R X ⥤ Q X :=
  ((withLine.{u,v} P h).app (O X)).toFunctor

/-- The action on arrows is the restriction of the given isomorphism to
the intersection of the degree-zero steps. -/
theorem intersectionLine_app_toFunctor (X : C) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor =
      zeroStages.{u,v} P h X ⋙ windowFunctor (0 : I → ℤ) := by rfl

/-- The selected window functor agrees with intersection after forgetting the line
structure. -/
theorem intersectionLine_app_eq_select (X : C) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor =
      (labelledPropertyAt P X).ι ⋙ Mod.Labelled.select (integerLabels n) ⋙
        Mod.Labelled.windowFunctor 0 := by
  rw [intersectionLine_app_toFunctor]
  refine CategoryTheory.Functor.ext (fun M ↦ (windowFunctor_obj _ _).trans
    (Mod.Labelled.windowFunctor_obj _ _).symm) ?_
  intro M N f
  simp only [Functor.comp_map, windowFunctor_map, Mod.Labelled.windowFunctor_map,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  rfl

theorem intersectionLine_obj (M : R X) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor.obj M =
      ((⨅ i, filtration M.obj i 0 : Subobject M.obj.W.X) : (S.obj X).Modules) := by
  refine (windowFunctor_obj (0 : I → ℤ) ((zeroStages.{u,v} P h X).obj M)).trans ?_
  exact congrArg Subobject.underlying.obj (window_select_integerLabels M.obj 0)

/-- The resulting module is invertible, including over nonreduced schemes. -/
theorem intersectionLine_invertible (M : R X) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (S.obj X)
      (((intersectionLine.{u,v} P h).app (O X)).toFunctor.obj M) := by
  rw [intersectionLine_obj, ← isVectorBundleOfRank_one]
  exact (h X M).fixedRank (by decide)

/-- The canonical inclusion of the common line in the original module. -/
def intersectionInclusion (M : R X) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor.obj M ⟶ M.obj.W.X :=
  inclusion (0 : I → ℤ) ((zeroStages.{u,v} P h X).obj M)

theorem intersectionInclusion_eq (M : R X) :
    intersectionInclusion.{u,v} P h M =
      eqToHom (intersectionLine_obj.{u,v} P h M) ≫ (⨅ i, filtration M.obj i 0).arrow := by
  have e : window ((zeroStages.{u,v} P h X).obj M) (0 : I → ℤ) =
      (⨅ i, filtration M.obj i 0 : Subobject M.obj.W.X) := by
    exact window_select_integerLabels M.obj 0
  unfold intersectionInclusion
  erw [inclusion_eq, ← Subobject.arrow_congr _ _ e, ← Category.assoc, eqToHom_trans]
  rfl

instance mono_intersectionInclusion (M : R X) : Mono (intersectionInclusion.{u,v} P h M) :=
  mono_inclusion (0 : I → ℤ) ((zeroStages.{u,v} P h X).obj M)

@[simp]
theorem intersectionLine_map_inclusion {M N : R X} (a : M ⟶ N) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor.map a ≫
        intersectionInclusion.{u,v} P h N =
      intersectionInclusion.{u,v} P h M ≫ a.hom.iso.hom.hom := by
  exact map_inclusion (0 : I → ℤ) ((zeroStages.{u,v} P h X).map a)

-- In these fibres `reassoc` leaves the extra map outside a left-associated
-- composite. State the right-associated forms directly for the simplifier.
@[simp]
theorem intersectionLine_map_inclusion_assoc {M N : R X} (a : M ⟶ N)
    {T : (S.obj X).Modules} (g : N.obj.W.X ⟶ T) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor.map a ≫
        intersectionInclusion.{u,v} P h N ≫ g =
      intersectionInclusion.{u,v} P h M ≫ a.hom.iso.hom.hom ≫ g := by
  exact (Category.assoc _ _ g).symm.trans <|
    (congrArg (· ≫ g)
      (intersectionLine_map_inclusion.{u,v} P h a)).trans (Category.assoc _ _ g)

/-- Central units act with weight one on the common line. -/
@[simp] theorem intersectionLine_map_scalar (M : R X) (z : Γ(S.obj X, ⊤)ˣ) :
    ((intersectionLine.{u,v} P h).app (O X)).toFunctor.map
        (labelledScalars _ M z).asIso.hom =
      Scheme.Modules.globalSectionsSmul
        (((intersectionLine.{u,v} P h).app (O X)).toFunctor.obj M)
        (↑z : Γ(S.obj X, ⊤)) := by
  apply (cancel_mono (intersectionInclusion.{u,v} P h M)).mp
  erw [intersectionLine_map_inclusion, labelledScalars_hom, globalSectionsSmul_naturality]
  rfl

theorem intersectionLine_naturality_hom_app (f : X ⟶ Y) (M : R Y) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).hom.toNatTrans.app M =
      ((preservesWindow_windowProperty A (0 : I → ℤ) (r := 1)
        one_ne_zero).naturality f).hom.app
        ((zeroStages.{u,v} P h Y).obj M) := by
  dsimp only [intersectionLine]
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    withLine_naturality_hom_app.{u,v} P h f.op.toLoc M,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

theorem intersectionLine_naturality_inv_app (f : X ⟶ Y) (M : R Y) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).inv.toNatTrans.app M =
      ((preservesWindow_windowProperty A (0 : I → ℤ) (r := 1)
        one_ne_zero).naturality f).inv.app
        ((zeroStages.{u,v} P h Y).obj M) := by
  dsimp only [intersectionLine]
  erw [Pseudofunctor.StrongTrans.comp_naturality_inv_app,
    withLine_naturality_inv_app.{u,v} P h f.op.toLoc M,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

@[simp]
theorem intersectionLine_naturality_hom_inclusion (f : X ⟶ Y) (M : R Y) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).hom.toNatTrans.app M ≫
        (pullback (S.map f)).map (intersectionInclusion.{u,v} P h M) =
      intersectionInclusion.{u,v} P h ((windowTransition P f).obj M) := by
  rw [intersectionLine_naturality_hom_app]
  exact (preservesWindow_windowProperty A (0 : I → ℤ) (r := 1)
    one_ne_zero).naturality_hom_inclusion f ((zeroStages.{u,v} P h Y).obj M)

@[simp]
theorem intersectionLine_naturality_hom_inclusion_assoc (f : X ⟶ Y) (M : R Y)
    {T : (S.obj X).Modules} (g : (pullback (S.map f)).obj M.obj.W.X ⟶ T) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).hom.toNatTrans.app M ≫
        (pullback (S.map f)).map (intersectionInclusion.{u,v} P h M) ≫ g =
      intersectionInclusion.{u,v} P h ((windowTransition P f).obj M) ≫ g := by
  exact (Category.assoc _ _ g).symm.trans <|
    (congrArg (· ≫ g)
      (intersectionLine_naturality_hom_inclusion.{u,v} P h f M))

@[simp]
theorem intersectionLine_naturality_inv_inclusion (f : X ⟶ Y) (M : R Y) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).inv.toNatTrans.app M ≫
        intersectionInclusion.{u,v} P h ((windowTransition P f).obj M) =
      (pullback (S.map f)).map (intersectionInclusion.{u,v} P h M) := by
  rw [intersectionLine_naturality_inv_app]
  exact (preservesWindow_windowProperty A (0 : I → ℤ) (r := 1)
    one_ne_zero).naturality_inv_inclusion f ((zeroStages.{u,v} P h Y).obj M)

@[simp]
theorem intersectionLine_naturality_inv_inclusion_assoc (f : X ⟶ Y) (M : R Y)
    {T : (S.obj X).Modules} (g : ((windowTransition P f).obj M).obj.W.X ⟶ T) :
    ((intersectionLine.{u,v} P h).naturality f.op.toLoc).inv.toNatTrans.app M ≫
        intersectionInclusion.{u,v} P h ((windowTransition P f).obj M) ≫ g =
      (pullback (S.map f)).map (intersectionInclusion.{u,v} P h M) ≫ g := by
  exact (Category.assoc _ _ g).symm.trans <|
    (congrArg (· ≫ g)
      (intersectionLine_naturality_inv_inclusion.{u,v} P h f M))

end AlgebraicGeometry.Scheme.Modules.Filtration.RayDiagram
