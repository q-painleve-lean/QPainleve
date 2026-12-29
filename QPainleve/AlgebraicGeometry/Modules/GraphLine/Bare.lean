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

theorem tensorBareGraphIso_hom_app (L : InvertibleSheaf S) :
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

/-- Twisting the bare graph agrees with putting the prescribed
coefficient directly on the section. -/
def bareGraphTwistIso : f.bareGraphTwist ≅ f.graphLine := by
  refine NatIso.ofComponents (fun p ↦ Core.isoMk
    ((f.tensorBareGraphIso p.1.as).app p.2.of ≪≫ (eqToIso (f.graphLine_obj_of p)).symm)) ?_
  rintro ⟨⟨t⟩, L⟩ ⟨⟨u⟩, M⟩ ⟨a, b⟩
  obtain rfl : t = u := Discrete.eq_of_hom a
  obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
  apply Core.hom_ext
  simp only [bareGraphTwist, Functor.uncurry_obj_map, Discrete.functor_map, NatTrans.id_app,
    Category.id_comp, Discrete.functor_obj, coreCategory_comp_iso, Iso.trans_hom,
    Core.isoMk_hom_iso, Functor.core_map_iso_hom, Iso.symm_hom, eqToIso.inv]
  erw [f.graphLine_map_iso_hom t b]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  erw [← Category.assoc, (f.tensorBareGraphIso t).hom.naturality b.iso.hom, Category.assoc]

@[simp] theorem bareGraphTwistIso_hom_app_iso
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.bareGraphTwistIso.hom.app p).iso = eqToIso (f.bareGraphTwist_obj_of p) ≪≫
      (f.tensorBareGraphIso p.1.as).app p.2.of ≪≫ (eqToIso (f.graphLine_obj_of p)).symm := by
  erw [eqToIso_refl, Iso.refl_trans]
  rfl

end AlgebraicGeometry.Scheme.Hom
