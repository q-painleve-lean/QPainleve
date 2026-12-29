/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.TensorSection
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Functor

/-! # The bare graph and its tensor twists -/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (s : SplitEpi f)

/-- Tensor the bare graph by the pullback of a line from the base. -/
def tensorBareGraph : InvertibleSheaf S ⥤ X.Modules :=
  (SheafOfModules.isInvertible S).ι ⋙ pullback f ⋙
    tensorRight ((pushforward s.section_).obj (𝟙_ S.Modules))

@[simp] theorem tensorBareGraph_obj (L : InvertibleSheaf S) :
    (f.tensorBareGraph s).obj L =
      (pullback f).obj L.obj ⊗ (pushforward s.section_).obj (𝟙_ S.Modules) := by rfl

@[simp] theorem tensorBareGraph_map {L M : InvertibleSheaf S} (a : L ⟶ M) :
    (f.tensorBareGraph s).map a = eqToHom (f.tensorBareGraph_obj s L) ≫
      (pullback f).map a.hom ▷ (pushforward s.section_).obj (𝟙_ S.Modules) ≫
        eqToHom (f.tensorBareGraph_obj s M).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The tensor twist of the bare graph by a line is its direct image,
naturally in all linear maps of lines. -/
def tensorBareGraphIso : f.tensorBareGraph s ≅
    (SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_ := by
  refine NatIso.ofComponents (fun L ↦ f.tensorPushforwardSectionIso s
    ((InvertibleSheaf.toFiniteLocallyFree S).obj L) (𝟙_ S.Modules) ≪≫
      (pushforward s.section_).mapIso (ρ_ L.obj)) ?_
  intro L M a
  dsimp only [tensorBareGraph, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
    ObjectProperty.ι_map]
  erw [tensorPushforwardSectionIso_naturality_left_assoc f s (L :=
    (InvertibleSheaf.toFiniteLocallyFree S).obj L) (L' :=
    (InvertibleSheaf.toFiniteLocallyFree S).obj M) a.hom]
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  erw [rightUnitor_naturality (C := S.Modules) a.hom]

@[simp] theorem tensorBareGraphIso_hom_app (L : InvertibleSheaf S) :
    (f.tensorBareGraphIso s).hom.app L = eqToHom (f.tensorBareGraph_obj s L) ≫
      (f.tensorPushforwardSectionIso s ((InvertibleSheaf.toFiniteLocallyFree S).obj L)
        (𝟙_ S.Modules)).hom ≫ (pushforward s.section_).map (ρ_ L.obj).hom := by
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- Allow the section and line to vary simultaneously. -/
def bareGraphTwist : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ⥤ Core X.Modules :=
  Functor.uncurry.obj (Discrete.functor fun t : SplitEpi f ↦ (f.tensorBareGraph t).core)

@[simp] theorem bareGraphTwist_obj_of (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.bareGraphTwist.obj p).of = (f.tensorBareGraph p.1.as).obj p.2.of := by rfl

@[simp] theorem bareGraphTwist_map_iso_hom {L M : Core (InvertibleSheaf S)} (a : L ⟶ M) :
    (f.bareGraphTwist.map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M))
      ⟨𝟙 _, a⟩).iso.hom = eqToHom (by simp) ≫
        (pullback f).map a.iso.hom.hom ▷ (pushforward s.section_).obj (𝟙_ S.Modules) ≫
          eqToHom (by simp) := by
  simp only [bareGraphTwist, Functor.uncurry_obj_map, Discrete.functor_map,
    NatTrans.id_app, Category.id_comp, Discrete.functor_obj]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact f.tensorBareGraph_map s a.iso.hom

/-- Twisting the bare graph agrees with putting the prescribed
coefficient directly on the section. -/
def bareGraphTwistIso : f.bareGraphTwist ≅ f.graphLine :=
  Functor.uncurry.mapIso (Discrete.natIso
    (G := Discrete.functor fun t : SplitEpi f ↦
      ((SheafOfModules.isInvertible S).ι ⋙ pushforward t.section_).core)
    fun t ↦ (f.tensorBareGraphIso t.as).core) ≪≫
    (eqToIso f.graphLine_def).symm

instance bareGraphTwist_faithful : f.bareGraphTwist.Faithful :=
  Functor.Faithful.of_iso f.bareGraphTwistIso.symm

instance bareGraphTwist_full [IsSeparated f] : f.bareGraphTwist.Full :=
  Functor.Full.of_iso f.bareGraphTwistIso.symm

@[simp] theorem bareGraphTwistIso_hom_app_iso
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.bareGraphTwistIso.hom.app p).iso = eqToIso (f.bareGraphTwist_obj_of p) ≪≫
      (f.tensorBareGraphIso p.1.as).app p.2.of ≪≫ (eqToIso (f.graphLine_obj_of p)).symm := by
  erw [eqToIso_refl, Iso.refl_trans]
  unfold bareGraphTwistIso bareGraphTwist
  rw [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, eqToIso.inv,
    CategoryTheory.eqToHom_app, coreCategory_comp_iso, Core.eqToHom_iso]
  rfl

end AlgebraicGeometry.Scheme.Hom
