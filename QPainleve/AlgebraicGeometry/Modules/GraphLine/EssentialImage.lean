/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Presentation
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! # Intrinsic characterization of the groupoid of graph lines -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The intrinsic conditions on a module, without a chosen section
or trivialization. Only its scheme-theoretic support must be affine
over the base. -/
def graphLineProperty : ObjectProperty (Core X.Modules) := fun M ↦
  ∃ (_ : M.of.IsQuasicoherent)
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U)),
    IsAffineHom ((M.of.annihilator hM).subschemeι ≫ f) ∧
      SheafOfModules.isInvertible S ((pushforward f).obj M.of)

/-- Membership is equivalent to finite type quasi-coherence, affine support
over the base and invertibility of the direct image. -/
theorem graphLineProperty_iff (M : Core X.Modules) : f.graphLineProperty M ↔
    ∃ (_ : M.of.IsQuasicoherent)
      (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U)),
      IsAffineHom ((M.of.annihilator hM).subschemeι ≫ f) ∧
        SheafOfModules.isInvertible S ((pushforward f).obj M.of) := by rfl

/-- From affine support and a line on the base one recovers a graph
presentation, even without separatedness of the ambient morphism. -/
theorem graphLineProperty_le_essImage : f.graphLineProperty ≤ f.graphLine.essImage := by
  rintro M ⟨hQ, hM, hA, hL⟩
  obtain ⟨s, -, ⟨e⟩⟩ := f.exists_section_of_invertible_pushforward M.of hM hL
  let p : Discrete (SplitEpi f) × Core (InvertibleSheaf S) :=
    ⟨Discrete.mk s, ⟨⟨(pushforward f).obj M.of, hL⟩⟩⟩
  exact ⟨p, ⟨Core.isoMk (eqToIso (graphLine_obj_of f p) ≪≫ e.symm)⟩⟩

variable [IsSeparated f]

/-- Every graph line has affine scheme-theoretic support and pushes
forward to an invertible module. These conditions are also sufficient. -/
theorem graphLine_essImage : f.graphLine.essImage = f.graphLineProperty := by
  refine le_antisymm ?_ f.graphLineProperty_le_essImage
  rintro M ⟨p, ⟨e⟩⟩
  let s := p.1.as
  let L := p.2.of
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  let a : M.of ≅ (pushforward s.section_).obj L.obj :=
    e.inv.iso ≪≫ eqToIso (graphLine_obj_of f p)
  have hQ : M.of.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso a.symm inferInstance
  have hM (U : X.affineOpens) : Module.Finite Γ(X, U) Γ(M.of, U) := by
    have := L.obj.finite_sections_pushforward s.section_ U.val U.property
    exact Module.Finite.equiv (sectionsLinearEquiv a U).symm
  refine ⟨hQ, hM, ?_, ?_⟩
  · rw [s.section_.annihilator_eq_ker_of_iso_pushforward_line L hM a]
    have := s.section_.isIso_ker_subschemeι_comp s.id
    infer_instance
  · exact (SheafOfModules.isInvertible S).prop_of_iso
      ((pushforward f).mapIso a ≪≫ (pushforwardSectionIso f s).app L.obj).symm L.property

end AlgebraicGeometry.Scheme.Hom
