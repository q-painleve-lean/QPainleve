/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Affine
import QPainleve.AlgebraicGeometry.Modules.Restriction.Unit
import QPainleve.AlgebraicGeometry.Modules.Pushforward.ClosedImmersion
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # Recognition of graph lines on a relatively affine open -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : X.Opens}

/-- A line on the base suffices even if only an open containing the
support is relatively affine. The section reconstructed there is closed
in the ambient scheme without requiring separatedness of the ambient map. -/
theorem graphLineProperty_iff_isInvertible_pushforward_of_isZero_restrict
    [IsAffineHom (V.ι ≫ f)] (hUV : U ⊔ V = ⊤)
    (M : Core X.Modules) [(M.of.restrict V.ι).IsQuasicoherent]
    (hM : IsZero (M.of.restrict U.ι)) :
    f.graphLineProperty M ↔ SheafOfModules.isInvertible Y ((pushforward f).obj M.of) := by
  refine ⟨fun h ↦ h.isInvertible_pushforward, fun h ↦ ?_⟩
  have := isIso_restrictAdjunction_unit_app_of_isZero hUV hM
  let e := asIso ((restrictAdjunction V.ι).unit.app M.of)
  let N := M.of.restrict V.ι
  have hv : (V.ι ≫ f).graphLineProperty (Core.mk N) :=
    ((V.ι ≫ f).graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom _).2
      ((SheafOfModules.isInvertible Y).prop_of_iso
        ((pushforward f).mapIso e ≪≫ (pushforwardComp V.ι f).app N) h)
  obtain ⟨s, hs, L, ⟨d⟩⟩ := ((V.ι ≫ f).graphLineProperty_iff_exists_closed _).1 hv
  let a := e ≪≫ (pushforward V.ι).mapIso d ≪≫ (pushforwardComp s.section_ V.ι).app L.obj
  have hz : IsZero (((pushforward (s.section_ ≫ V.ι)).obj L.obj).restrict U.ι) :=
    hM.of_iso ((Scheme.Modules.restrictFunctor U.ι).mapIso a).symm
  have hc := isClosedImmersion_comp_ι_of_isZero_restrict_pushforward_of_stalkSupport_eq_univ
    s.section_ hUV L.obj (by simp) hz
  exact (f.graphLineProperty_iff_exists_closed M).2
    ⟨⟨s.section_ ≫ V.ι, by rw [Category.assoc, s.id]⟩, hc, L, ⟨a⟩⟩

end AlgebraicGeometry.Scheme.Hom
