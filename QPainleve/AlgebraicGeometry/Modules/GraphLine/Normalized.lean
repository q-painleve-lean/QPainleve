/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.TensorDual.Family
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Bare
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Equivalence

/-! # Graph lines with a prescribed reference line on each section

If the bare graph of a section s evaluates to V(s), a coefficient line
L on the graph has evaluation L ⊗ V(s). To prescribe M as evaluation
we therefore put M ⊗ V(s)ᵛ on the graph.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : SplitEpi f → InvertibleSheaf S)

local notation "C" => Core (InvertibleSheaf S)
local notation "P" => Discrete (SplitEpi f) × C
local notation "E" => InvertibleSheaf.tensorDualFamilyEquivalence V

/-- Realize a prescribed line after cancelling the contribution of
the bare graph. This still makes sense without separatedness. -/
def normalizedGraphLine : P ⥤ Core X.Modules :=
  (E).functor ⋙ f.graphLine

@[simp] theorem normalizedGraphLine_obj_of (p : P) :
    ((f.normalizedGraphLine V).obj p).of =
      (pushforward p.1.as.section_).obj (p.2.of.obj ⊗ (V p.1.as).dual.obj) := by
  rw [normalizedGraphLine, Functor.comp_obj,
    InvertibleSheaf.tensorDualFamilyEquivalence_functor_obj, graphLine_obj_of]
  rfl

/-- A line isomorphism acts by its tensor product with the identity
of the dual reference line, pushed along the unchanged section. -/
@[simp] theorem normalizedGraphLine_map_iso_hom (s : SplitEpi f) {L M : C} (a : L ⟶ M) :
    ((f.normalizedGraphLine V).map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M))
      ⟨𝟙 _, a⟩).iso.hom = eqToHom (f.normalizedGraphLine_obj_of V (Discrete.mk s, L)) ≫
        (pushforward s.section_).map (a.iso.hom.hom ▷ (V s).dual.obj) ≫
          eqToHom (f.normalizedGraphLine_obj_of V (Discrete.mk s, M)).symm := by
  have h (G : P ⥤ Core X.Modules) (b : (G.obj (Discrete.mk s, L)).of =
      (pushforward s.section_).obj (L.of.obj ⊗ (V s).dual.obj))
      (c : (G.obj (Discrete.mk s, M)).of =
      (pushforward s.section_).obj (M.of.obj ⊗ (V s).dual.obj))
      (he : G = Functor.overDiscrete (fun i ↦ (tensorRight (V i).dual).core) ⋙ f.graphLine) :
      (G.map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M)) ⟨𝟙 _, a⟩).iso.hom =
        eqToHom b ≫ (pushforward s.section_).map (a.iso.hom.hom ▷ (V s).dual.obj) ≫
          eqToHom c.symm := by
    subst G
    erw [Functor.comp_map, Functor.overDiscrete_map, Functor.map_comp, Functor.map_comp,
      eqToHom_map, eqToHom_map, coreCategory_comp_iso, coreCategory_comp_iso,
      Iso.trans_hom, Iso.trans_hom, graphLine_map_iso_hom]
    simp only [Core.eqToHom_iso, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  exact h (f.normalizedGraphLine V) (f.normalizedGraphLine_obj_of V (Discrete.mk s, L))
    (f.normalizedGraphLine_obj_of V (Discrete.mk s, M))
    (by rw [normalizedGraphLine, InvertibleSheaf.tensorDualFamilyEquivalence_functor])

theorem normalizedGraphLine_def :
    f.normalizedGraphLine V = (E).functor ⋙ f.graphLine := by rfl

instance normalizedGraphLine_faithful : (f.normalizedGraphLine V).Faithful := by
  rw [normalizedGraphLine_def]
  infer_instance

instance normalizedGraphLine_full [IsSeparated f] : (f.normalizedGraphLine V).Full := by
  rw [normalizedGraphLine_def]
  infer_instance

/-- After twisting by the pullback of the corrected coefficient, the
bare graph realizes the normalized family. -/
def normalizedBareGraphIso : (E).functor ⋙ f.bareGraphTwist ≅ f.normalizedGraphLine V :=
  Functor.isoWhiskerLeft _ f.bareGraphTwistIso

@[simp] theorem normalizedBareGraphIso_hom_app (p : P) :
    (f.normalizedBareGraphIso V).hom.app p =
      f.bareGraphTwistIso.hom.app ((E).functor.obj p) ≫
        eqToHom (by rw [normalizedGraphLine_def]; rfl) := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

variable (s : SplitEpi f)

/-- On one section the normalized functor is ordinary tensor and
pushforward, restricted to line isomorphisms. -/
def normalizedGraphLineAtIso :
    CategoryTheory.Prod.sectR (Discrete.mk s) C ⋙ f.normalizedGraphLine V ⋙ Core.inclusion _ ≅
      Core.inclusion _ ⋙ tensorRight (V s).dual ⋙
        (SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_ := by
  refine NatIso.ofComponents
    (fun L ↦ eqToIso (f.normalizedGraphLine_obj_of V (Discrete.mk s, L))) ?_
  intro L M a
  change ((f.normalizedGraphLine V).map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M))
    ⟨𝟙 _, a⟩).iso.hom ≫ eqToHom (f.normalizedGraphLine_obj_of V (Discrete.mk s, M)) =
      eqToHom (f.normalizedGraphLine_obj_of V (Discrete.mk s, L)) ≫ _
  rw [normalizedGraphLine_map_iso_hom, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]
  rfl

@[simp] theorem normalizedGraphLineAtIso_hom_app (L : C) :
    (f.normalizedGraphLineAtIso V s).hom.app L =
      eqToHom (f.normalizedGraphLine_obj_of V (Discrete.mk s, L)) := by rfl

variable [IsSeparated f]

/-- Classify graph lines by the section and their prescribed evaluation. -/
@[simps! unitIso_hom_app unitIso_inv_app counitIso_hom_app counitIso_inv_app]
def normalizedGraphLineEquiv : P ≌ f.graphLineProperty.FullSubcategory :=
  (E).trans f.graphLineEquiv

theorem normalizedGraphLineEquiv_def :
    f.normalizedGraphLineEquiv V = (E).trans f.graphLineEquiv := by rfl

theorem normalizedGraphLineEquiv_functor :
    (f.normalizedGraphLineEquiv V).functor = (E).functor ⋙ f.graphLineEquiv.functor := by rfl

theorem normalizedGraphLineEquiv_inverse :
    (f.normalizedGraphLineEquiv V).inverse = f.graphLineEquiv.inverse ⋙ (E).inverse := by rfl

@[simp] theorem normalizedGraphLineEquiv_functor_obj_obj (p : P) :
    ((f.normalizedGraphLineEquiv V).functor.obj p).obj = (f.normalizedGraphLine V).obj p := by
  rw [normalizedGraphLineEquiv_functor, Functor.comp_obj, graphLineEquiv_functor_obj_obj]
  rfl

@[simp] theorem normalizedGraphLineEquiv_functor_map_hom {p q : P} (a : p ⟶ q) :
    ((f.normalizedGraphLineEquiv V).functor.map a).hom =
      eqToHom (f.normalizedGraphLineEquiv_functor_obj_obj V p) ≫
        (f.normalizedGraphLine V).map a ≫
          eqToHom (f.normalizedGraphLineEquiv_functor_obj_obj V q).symm := by
  rw [Functor.congr_hom (normalizedGraphLineEquiv_functor f V),
    Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, graphLineEquiv_functor_map_hom]
  simp only [ObjectProperty.eqToHom_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans]
  rfl

/-- The section is obtained by the same annihilator construction, and
its recovered line is tensored back by the reference line. -/
@[simp] theorem normalizedGraphLineEquiv_inverse_obj (M : f.graphLineProperty.FullSubcategory) :
    (f.normalizedGraphLineEquiv V).inverse.obj M =
      let p := f.graphLineEquiv.inverse.obj M
      (p.1, ⟨p.2.of ⊗ V p.1.as⟩) := by
  rw [normalizedGraphLineEquiv_inverse, Functor.comp_obj,
    InvertibleSheaf.tensorDualFamilyEquivalence_inverse_obj]

end AlgebraicGeometry.Scheme.Hom
