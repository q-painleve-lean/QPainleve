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

/-- The direct image recovers the line, without having to pick a section. -/
theorem graphLineProperty.isInvertible_pushforward {f : X ⟶ S} {M : Core X.Modules}
    (h : f.graphLineProperty M) :
    SheafOfModules.isInvertible S ((pushforward f).obj M.of) := by
  obtain ⟨_, _, _, hL⟩ := (f.graphLineProperty_iff M).mp h
  exact hL

/-- The affine support in the defining condition is automatically a
section, including when the ambient morphism is not separated. -/
theorem graphLineProperty.isIso_support {f : X ⟶ S} {M : Core X.Modules}
    (h : f.graphLineProperty M) [M.of.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U)) :
    IsIso ((M.of.annihilator hM).subschemeι ≫ f) := by
  obtain ⟨_, _, ha, hL⟩ := (f.graphLineProperty_iff M).mp h
  exact f.isIso_support_of_invertible_pushforward M.of hM hL

/-- The scheme structure of the support, defined from the sheaf itself. -/
def graphLineIdeal (M : f.graphLineProperty.FullSubcategory) : X.IdealSheafData :=
  let h := (f.graphLineProperty_iff M.obj).mp M.property
  letI := h.choose
  M.obj.of.annihilator h.choose_spec.choose

theorem graphLineIdeal_eq (M : f.graphLineProperty.FullSubcategory)
    [M.obj.of.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.obj.of, U)) :
    f.graphLineIdeal M = M.obj.of.annihilator hM := by rfl

/-- The scheme structure of the graph is invariant under isomorphisms
of the ambient modules. -/
theorem graphLineIdeal_congr {M N : f.graphLineProperty.FullSubcategory}
    (e : M.obj.of ≅ N.obj.of) : f.graphLineIdeal M = f.graphLineIdeal N := by
  obtain ⟨hQ, hM, -⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨hR, hN, -⟩ := (f.graphLineProperty_iff N.obj).mp N.property
  rw [f.graphLineIdeal_eq M hM, f.graphLineIdeal_eq N hN]
  exact annihilator_congr hM e

theorem exists_closed_section_graphLineIdeal (M : f.graphLineProperty.FullSubcategory) :
    ∃ s : SplitEpi f, IsClosedImmersion s.section_ ∧ f.graphLineIdeal M = s.section_.ker := by
  obtain ⟨hQ, hM, hA, hL⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  obtain ⟨s, hs, he, -⟩ := f.exists_section_of_invertible_pushforward M.obj.of hM hL
  exact ⟨s, hs, (f.graphLineIdeal_eq M hM).trans he.symm⟩

/-- Without separatedness the intrinsic groupoid consists exactly of
the sheaves carried by *closed* sections. -/
theorem graphLineProperty_iff_exists_closed (M : Core X.Modules) :
    f.graphLineProperty M ↔
      ∃ s : SplitEpi f, IsClosedImmersion s.section_ ∧
        ∃ L : InvertibleSheaf S, Nonempty (M.of ≅ (pushforward s.section_).obj L.obj) := by
  constructor
  · rintro ⟨hQ, hM, hA, hL⟩
    obtain ⟨s, hs, -, e⟩ := f.exists_section_of_invertible_pushforward M.of hM hL
    exact ⟨s, hs, ⟨_, hL⟩, e⟩
  rintro ⟨s, hs, L, ⟨a⟩⟩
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

instance graphLineProperty_isClosedUnderIsomorphisms :
    f.graphLineProperty.IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    obtain ⟨s, hs, L, ⟨α⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp h
    exact (f.graphLineProperty_iff_exists_closed N).mpr ⟨s, hs, L, ⟨e.inv.iso ≪≫ α⟩⟩

/-- Every object with the intrinsic property has a graph presentation. -/
theorem graphLineProperty_le_essImage : f.graphLineProperty ≤ f.graphLine.essImage := by
  intro M h
  obtain ⟨s, -, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp h
  let p : Discrete (SplitEpi f) × Core (InvertibleSheaf S) := (Discrete.mk s, ⟨L⟩)
  exact ⟨p, ⟨Core.isoMk (eqToIso (graphLine_obj_of f p) ≪≫ e.symm)⟩⟩

variable [IsSeparated f]

/-- Every graph line has affine scheme-theoretic support and pushes
forward to an invertible module. These conditions are also sufficient. -/
theorem graphLine_essImage : f.graphLine.essImage = f.graphLineProperty := by
  refine le_antisymm ?_ f.graphLineProperty_le_essImage
  rintro M ⟨p, ⟨e⟩⟩
  exact (f.graphLineProperty_iff_exists_closed M).mpr
    ⟨p.1.as, p.1.as.section_.isClosedImmersion_of_comp_eq_id p.1.as.id, p.2.of,
      ⟨e.inv.iso ≪≫ eqToIso (graphLine_obj_of f p)⟩⟩

end AlgebraicGeometry.Scheme.Hom
