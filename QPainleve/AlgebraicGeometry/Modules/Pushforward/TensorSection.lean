/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-! # Tensoring a sheaf on the graph of a section -/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (s : SplitEpi f)

/-- Pulling a base module back to the total space and then along
a section recovers it naturally. -/
def pullbackSectionIso : pullback f ⋙ pullback s.section_ ≅ 𝟭 S.Modules :=
  pullbackComp s.section_ f ≪≫ eqToIso (congrArg pullback s.id) ≪≫ pullbackId S

@[simp] theorem pullbackSectionIso_hom_app (M : S.Modules) :
    (f.pullbackSectionIso s).hom.app M = (pullbackComp s.section_ f).hom.app M ≫
      eqToHom (congrArg (fun g ↦ (pullback g).obj M) s.id) ≫ (pullbackId S).hom.app M := by
  simp [pullbackSectionIso]

private theorem isIso_projection (L : FiniteLocallyFreeSheaf S) (N : S.Modules) :
    IsIso (s.section_.tensorPushforwardHom ((pullback f).obj L.obj) N) := by
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact isIso_tensorPushforwardHom s.section_
    ((FiniteLocallyFreeSheaf.pullback f).obj L) N

/-- A vector bundle pulled up from the base acts on a sheaf carried by a section
by tensoring the original module on the base. -/
def tensorPushforwardSectionIso (L : FiniteLocallyFreeSheaf S) (N : S.Modules) :
    (pullback f).obj L.obj ⊗ (pushforward s.section_).obj N ≅
      (pushforward s.section_).obj (L.obj ⊗ N) := by
  have := isIso_projection f s L N
  exact asIso (s.section_.tensorPushforwardHom ((pullback f).obj L.obj) N) ≪≫
    (pushforward s.section_).mapIso
      ((tensorRight N).mapIso ((f.pullbackSectionIso s).app L.obj))

theorem tensorPushforwardSectionIso_hom (L : FiniteLocallyFreeSheaf S) (N : S.Modules) :
    (f.tensorPushforwardSectionIso s L N).hom =
      s.section_.tensorPushforwardHom ((pullback f).obj L.obj) N ≫
        (pushforward s.section_).map ((f.pullbackSectionIso s).hom.app L.obj ▷ N) := by rfl

@[reassoc] theorem tensorPushforwardSectionIso_naturality_left
    {L L' : FiniteLocallyFreeSheaf S} (a : L.obj ⟶ L'.obj) (N : S.Modules) :
    (pullback f).map a ▷ (pushforward s.section_).obj N ≫
        (f.tensorPushforwardSectionIso s L' N).hom =
      (f.tensorPushforwardSectionIso s L N).hom ≫ (pushforward s.section_).map (a ▷ N) := by
  rw [tensorPushforwardSectionIso_hom, tensorPushforwardSectionIso_hom,
    tensorPushforwardHom_naturality_left_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← comp_whiskerRight, ← comp_whiskerRight]
  have h := (f.pullbackSectionIso s).hom.naturality a
  simp only [Functor.comp_map, Functor.id_map] at h
  rw [h]

@[reassoc] theorem tensorPushforwardSectionIso_naturality_right (L : FiniteLocallyFreeSheaf S)
    {N N' : S.Modules} (b : N ⟶ N') :
    (pullback f).obj L.obj ◁ (pushforward s.section_).map b ≫
        (f.tensorPushforwardSectionIso s L N').hom =
      (f.tensorPushforwardSectionIso s L N).hom ≫ (pushforward s.section_).map (L.obj ◁ b) := by
  rw [tensorPushforwardSectionIso_hom, tensorPushforwardSectionIso_hom,
    tensorPushforwardHom_naturality_right_assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, whisker_exchange]
  rfl

end AlgebraicGeometry.Scheme.Hom
