/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Diagram.PointsWithLine
public import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Core.Lift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.ObjectProperty
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver
import QPainleve.CategoryTheory.Category.Cat
import QPainleve.CategoryTheory.Sites.Descent.SigmaOver.Product

/-! # The point and line projections give a product on each fibre -/

public noncomputable section

open CategoryTheory Pseudofunctor TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} (f : X ⟶ S)

local notation "π" => Over.forget (Over.mk f)
local notation "H" => Pseudofunctor.core
  (Pseudofunctor.ObjectProperty.fullsubcategory (linesOn (π ⋙ Over.forget S)))

local instance (i : LocallyDiscrete (Over S)ᵒᵖ) : IsGroupoid ((pointsWithLine f).obj i) :=
  inferInstanceAs (IsGroupoid (sigmaOver.Obj (H) i.as.unop))

/-- The second projection, retaining invertibility and forgetting just the point. -/
def pointsWithLineToLines :
    pointsWithLine f ⟶ (linesOn (Over.forget S)).fullsubcategory.core :=
  ((linesOn (Over.forget S)).lift
    (pointsWithLineForgetPoint f ≫ (overDiagram (Over.forget S)).coreInclusion)
    (fun _ p ↦ p.fiber.of.property)).toCore

variable (i : LocallyDiscrete (Over S)ᵒᵖ)

@[simp] theorem pointsWithLineToLines_obj (p : sigmaOver.Obj (H) i.as.unop) :
    ((pointsWithLineToLines f).app i).toFunctor.obj p = p.fiber := by rfl

@[simp] theorem pointsWithLineToLines_map_ι (a : i.as.unop ⟶ Over.mk f)
    {L N : Core (InvertibleSheaf i.as.unop.left)} (e : L ⟶ N) :
    ((pointsWithLineToLines f).app i).toFunctor.map ((sigmaOver.ι (H) a).map e) =
      eqToHom (pointsWithLineToLines_obj f i ((sigmaOver.ι (H) a).obj L)) ≫ e ≫
        eqToHom (pointsWithLineToLines_obj f i ((sigmaOver.ι (H) a).obj N)).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Core.hom_ext
  apply CategoryTheory.ObjectProperty.hom_ext
  exact pointsWithLineForgetPoint_map_ι f i a e

private theorem pointsWithLineToLines_naturality_hom_app_iso_hom
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) (p : sigmaOver.Obj (H) i.as.unop) :
    (((pointsWithLineToLines f).naturality a).hom.toNatTrans.app p).iso.hom =
      𝟙 ((InvertibleSheaf.pullback a.as.unop.left).obj p.fiber.of) := by
  apply CategoryTheory.ObjectProperty.hom_ext
  change ((pointsWithLineForgetPoint f ≫ (overDiagram (Over.forget S)).coreInclusion).naturality
    a).hom.toNatTrans.app p = _
  erw [StrongTrans.comp_naturality_hom_app, coreInclusion_naturality_hom_app, Category.comp_id]
  exact pointsWithLineForgetPoint_naturality_hom_app_iso_hom f a p

/-- The line projection commutes with pullback on the nose. -/
theorem pointsWithLineToLines_map_app {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) :
    (pointsWithLine f).map a ≫ (pointsWithLineToLines f).app j =
      (pointsWithLineToLines f).app i ≫ (linesOn (Over.forget S)).fullsubcategory.core.map a := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext_of_iso
    (Cat.Hom.toNatIso ((pointsWithLineToLines f).naturality a)) (fun _ ↦ rfl) fun p ↦ ?_
  apply Core.hom_ext
  exact pointsWithLineToLines_naturality_hom_app_iso_hom f a p

@[simp] theorem pointsWithLineToLines_naturality
    {i j : LocallyDiscrete (Over S)ᵒᵖ} (a : i ⟶ j) :
    (pointsWithLineToLines f).naturality a = eqToIso (pointsWithLineToLines_map_app f a) := by
  refine Iso.ext (Cat.Hom₂.ext (NatTrans.ext (funext fun p ↦ ?_)))
  rw [eqToIso.hom, Cat.eqToHom_app]
  apply Core.hom_ext
  exact pointsWithLineToLines_naturality_hom_app_iso_hom f a p

/-- Restricting the line projection to a fixed point recovers the identity. -/
@[simp] theorem ι_comp_pointsWithLineToLines (a : i.as.unop ⟶ Over.mk f) :
    sigmaOver.ι (H) a ⋙ ((pointsWithLineToLines f).app i).toFunctor = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro L N e
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  erw [pointsWithLineToLines_map_ι, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The two projections give the product of the discrete category of relative
points and the groupoid of lines on each test scheme. -/
instance isEquivalence_fst_prod'_pointsWithLineToLines :
    (((sigmaOver.fst (H)).app i).toFunctor.prod'
      ((pointsWithLineToLines f).app i).toFunctor).IsEquivalence := by
  apply sigmaOver.isEquivalence_fst_prod'_of_comp_ι
  intro a
  rw [ι_comp_pointsWithLineToLines f i a]
  exact CategoryTheory.Equivalence.refl.isEquivalence_functor

/-- Viewing the line as a module recovers the original projection. -/
@[simp↓] theorem pointsWithLineToLines_comp_ι :
    ((pointsWithLineToLines f).app i).toFunctor ⋙
      (SheafOfModules.isInvertible i.as.unop.left).ι.core =
        ((pointsWithLineForgetPoint f).app i).toFunctor := by
  let : Groupoid ((pointsWithLine f).obj i) := Groupoid.ofIsGroupoid
  unfold pointsWithLineToLines
  rw [StrongTrans.toCore_app_toFunctor]
  erw [← Core.functorToCore_comp_right]
  change Core.functorToCore
    (((pointsWithLineForgetPoint f).app i).toFunctor ⋙ Core.inclusion (Modules i.as.unop.left)) = _
  erw [Core.functorToCore_comp_left (Core.inclusion (Modules i.as.unop.left)),
    Core.functorToCore_inclusion, CategoryTheory.Functor.comp_id]

/-- Including the line projection into modules recovers the original strong transformation. -/
@[simp] theorem pointsWithLineToLines_comp_ι_core :
    pointsWithLineToLines f ≫ (Pseudofunctor.ObjectProperty.ι (linesOn (Over.forget S))).core =
      pointsWithLineForgetPoint f := by
  have happ (i : LocallyDiscrete (Over S)ᵒᵖ) :
      (pointsWithLineToLines f ≫ (linesOn (Over.forget S)).ι.core).app i =
        (pointsWithLineForgetPoint f).app i :=
    Cat.Hom.ext (pointsWithLineToLines_comp_ι f i)
  refine StrongTrans.ext happ fun {i j} a ↦ ?_
  refine Cat.iso₂_hext (by rw [happ]) (by rw [happ]) fun p ↦ heq_of_eq ?_
  erw [StrongTrans.comp_naturality_hom_app]
  apply Core.hom_ext
  change (𝟙 _ ≫ (((pointsWithLineToLines f).naturality a).hom.toNatTrans.app p).iso.hom.hom) = _
  erw [Category.id_comp, pointsWithLineToLines_naturality_hom_app_iso_hom,
    pointsWithLineForgetPoint_naturality_hom_app_iso_hom]
  rfl

end AlgebraicGeometry.Scheme.Modules
