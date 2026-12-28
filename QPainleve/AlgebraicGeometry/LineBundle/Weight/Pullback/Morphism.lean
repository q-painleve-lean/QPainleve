/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Coherence

/-!
# Weight comparison along a morphism over a base arrow

A map of torsors over a change of base gives a monoidal comparison
of all the weight lines with their pullbacks.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf.Torsor

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    {U V W : Over S} {P : Sheaf.Torsor (G.over U)} {Q : Sheaf.Torsor (G.over V)}
    {R : Sheaf.Torsor (G.over W)}

/-- All the weights of a torsor over the slice of a scheme. -/
abbrev weights (P : Sheaf.Torsor (G.over U)) : Discrete M ⥤ U.left.Modules :=
  (χ.overScheme U).weightFunctor hJ hZ
    (Sheaf.Torsor.restrict (J.over U.left) U.iteratedSliceBackward P)

variable (a : V ⟶ U) (f : Q ⟶ (Sheaf.Torsor.overMapPullback a).obj P)

local notation "r " φ:arg => restrictMap (J.over V.left) V.iteratedSliceBackward φ
local notation "t" => transport (overScheme χ V) hJ hZ

/-- Transport along the fibre map followed by comparison with pullback. -/
def weightsMap : χ.weights hJ hZ Q ≅ χ.weights hJ hZ P ⋙ pullback a.left :=
  (t).mapIso (asIso (r f)) ≪≫ χ.weightPullback hJ hZ a P

@[simp] theorem weightsMap_hom_app (m : Discrete M) :
    (χ.weightsMap hJ hZ a f).hom.app m =
      ((t).map (r f)).app m ≫ (χ.weightPullbackIso hJ hZ a P m.as).hom := by
  exact congrArg (((t).map (r f)).app m ≫ ·) (χ.weightPullback_hom_app hJ hZ a P m)

instance weightsMap_isMonoidal : NatTrans.IsMonoidal (χ.weightsMap hJ hZ a f).hom := by
  let g := (t).map (r f)
  let e := (χ.weightPullback hJ hZ a P).hom
  have he : NatTrans.IsMonoidal e := by unfold e; infer_instance
  have hg : NatTrans.IsMonoidal g := by unfold g; infer_instance
  exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ g _ _ _ e hg he

@[simp] theorem weightsMap_inv_app (m : Discrete M) :
    (χ.weightsMap hJ hZ a f).inv.app m =
      (χ.weightPullbackIso hJ hZ a P m.as).inv ≫
        ((t).map (r (inv f))).app m := by
  have he := χ.weightPullback_inv_app hJ hZ a P m
  have hi : inv (r f) = r (inv f) :=
    ((Sheaf.Torsor.restrictFunctor (J.over V.left) V.iteratedSliceBackward
      (G.over V)).map_inv f).symm
  refine Eq.trans (congrArg (· ≫ ((t).map (inv (r f))).app m) he) ?_
  exact congrArg (fun u ↦ _ ≫ ((t).map u).app m) hi

/-- Over the identity the base comparison cancels transport by the torsor unit. -/
@[reassoc]
theorem weightsMap_id (P : Sheaf.Torsor (G.over U)) (m : Discrete M) :
    (χ.weightsMap hJ hZ (𝟙 U) ((overMapPullbackId G U).inv.app P)).hom.app m ≫
      (pullbackId U.left).hom.app ((χ.weights hJ hZ P).obj m) = 𝟙 _ := by
  obtain ⟨m⟩ := m
  erw [weightsMap_hom_app, Category.assoc]
  erw [weightPullbackIso_id, ← NatTrans.comp_app, ← Functor.map_comp, ← restrictMap_comp,
    Iso.inv_hom_id_app, restrictMap_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

variable (b : W ⟶ V) (g : R ⟶ (Sheaf.Torsor.overMapPullback b).obj Q)

/-- The comparison of weights respects composition in the category of torsors. -/
@[reassoc]
theorem weightsMap_comp (m : Discrete M) :
    (χ.weightsMap hJ hZ (b ≫ a) (g ≫ (overMapPullback b).map f ≫
      (overMapPullbackCompSymm G a b (b ≫ a) rfl).inv.app P)).hom.app m =
    (χ.weightsMap hJ hZ b g).hom.app m ≫
      (pullback b.left).map ((χ.weightsMap hJ hZ a f).hom.app m) ≫
        (pullbackComp b.left a.left).hom.app ((χ.weights hJ hZ P).obj m) := by
  obtain ⟨m⟩ := m
  erw [weightsMap_hom_app, weightsMap_hom_app, weightsMap_hom_app, Functor.map_comp,
    Category.assoc, Category.assoc, ← Category.assoc (χ.weightPullbackIso hJ hZ b Q m).hom,
    ← weightPullbackIso_naturality χ hJ hZ b m f,
    ← weightPullbackIso_comp χ hJ hZ a b P m, ← Category.assoc, ← NatTrans.comp_app,
    ← Functor.map_comp, ← restrictMap_comp, Category.assoc, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id, restrictMap_comp, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
