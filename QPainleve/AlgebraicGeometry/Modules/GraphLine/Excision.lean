/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Affine
import QPainleve.AlgebraicGeometry.Modules.Restriction.Unit
import QPainleve.AlgebraicGeometry.Modules.Pushforward.ClosedImmersion

/-! # Excision for graph lines -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : X.Opens}

/-- The graph-line condition can be checked on any open containing the support. -/
theorem graphLineProperty_iff_of_isZero_restrict (hUV : U ⊔ V = ⊤)
    (M : Core X.Modules) (hM : IsZero (M.of.restrict U.ι)) :
    f.graphLineProperty M ↔ (V.ι ≫ f).graphLineProperty (Core.mk (M.of.restrict V.ι)) := by
  constructor
  · intro h
    obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp h
    have hz : IsZero (((pushforward s.section_).obj L.obj).restrict U.ι) :=
      hM.of_iso ((Scheme.Modules.restrictFunctor U.ι).mapIso e).symm
    have hr := s.section_.image_stalkSupport_subset_compl_of_isZero_restrict_pushforward
      s.section_.isEmbedding.isInducing L.obj hz
    rw [show L.obj.stalkSupport = Set.univ by simp, Set.image_univ] at hr
    have hv : Set.range s.section_ ⊆ Set.range V.ι := by
      refine hr.trans ?_
      rw [V.range_ι, Set.compl_subset_iff_union, ← TopologicalSpace.Opens.coe_sup, hUV,
        TopologicalSpace.Opens.coe_top]
    let t := IsOpenImmersion.lift V.ι s.section_ hv
    have ht : t ≫ V.ι = s.section_ := IsOpenImmersion.lift_fac ..
    have : IsClosedImmersion (t ≫ V.ι) := ht.symm ▸ hs
    refine ((V.ι ≫ f).graphLineProperty_iff_exists_closed _).mpr
      ⟨⟨t, by rw [← Category.assoc, ht, s.id]⟩, IsClosedImmersion.of_comp t V.ι, L, ?_⟩
    exact ⟨(Scheme.Modules.restrictFunctor V.ι).mapIso
      (e ≪≫ (pushforwardCongr ht).symm.app L.obj ≪≫ (pushforwardComp t V.ι).symm.app L.obj) ≪≫
      asIso ((restrictAdjunction V.ι).counit.app ((pushforward t).obj L.obj))⟩
  intro hv
  have := isIso_restrictAdjunction_unit_app_of_isZero hUV hM
  let e := asIso ((restrictAdjunction V.ι).unit.app M.of)
  obtain ⟨s, hs, L, ⟨d⟩⟩ :=
    ((V.ι ≫ f).graphLineProperty_iff_exists_closed (Core.mk (M.of.restrict V.ι))).1 hv
  let a := e ≪≫ (pushforward V.ι).mapIso d ≪≫ (pushforwardComp s.section_ V.ι).app L.obj
  have hz : IsZero (((pushforward (s.section_ ≫ V.ι)).obj L.obj).restrict U.ι) :=
    hM.of_iso ((Scheme.Modules.restrictFunctor U.ι).mapIso a).symm
  have hc := isClosedImmersion_comp_ι_of_isZero_restrict_pushforward_of_stalkSupport_eq_univ
    s.section_ hUV L.obj (by simp) hz
  exact (f.graphLineProperty_iff_exists_closed M).2
    ⟨⟨s.section_ ≫ V.ι, by rw [Category.assoc, s.id]⟩, hc, L, ⟨a⟩⟩

/-- A line on the base suffices even if only an open containing the
support is relatively affine. The section reconstructed there is closed
in the ambient scheme without requiring separatedness of the ambient map. -/
theorem graphLineProperty_iff_isInvertible_pushforward_of_isZero_restrict
    [IsAffineHom (V.ι ≫ f)] (hUV : U ⊔ V = ⊤)
    (M : Core X.Modules) [(M.of.restrict V.ι).IsQuasicoherent]
    (hM : IsZero (M.of.restrict U.ι)) :
    f.graphLineProperty M ↔ SheafOfModules.isInvertible Y ((pushforward f).obj M.of) := by
  refine ⟨fun h ↦ h.isInvertible_pushforward, fun h ↦ ?_⟩
  apply (f.graphLineProperty_iff_of_isZero_restrict hUV M hM).mpr
  have := isIso_restrictAdjunction_unit_app_of_isZero hUV hM
  let e := asIso ((restrictAdjunction V.ι).unit.app M.of)
  let N := M.of.restrict V.ι
  exact ((V.ι ≫ f).graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom _).2
    ((SheafOfModules.isInvertible Y).prop_of_iso
      ((pushforward f).mapIso e ≪≫ (pushforwardComp V.ι f).app N) h)

end AlgebraicGeometry.Scheme.Hom
