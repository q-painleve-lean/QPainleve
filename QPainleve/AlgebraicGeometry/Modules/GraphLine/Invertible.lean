/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
import QPainleve.AlgebraicGeometry.Modules.GraphLine.Affine

/-! # The graph condition for a line bundle on the entire source -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : InvertibleSheaf X)

/-- If the sheaf is invertible on the entire source, the only possible
graph is the whole source, with its scheme structure. -/
@[simp] theorem graphLineProperty_iff_isIso_of_invertible :
    f.graphLineProperty ⟨L.obj⟩ ↔ IsIso f := by
  constructor
  · intro h
    let hL := fun U : X.affineOpens ↦ L.obj.finite_sections_of_isAffineOpen _ U.property
    have hs : IsIso ((L.obj.annihilator hL).subschemeι ≫ f) := h.isIso_support hL
    have : IsIso (L.obj.annihilator hL).subschemeι := by
      rw [Scheme.isIso_subschemeι_iff_eq_bot,
        annihilator_eq_ker_of_iso_pushforward_line (𝟙 X) L hL ((pushforwardId X).symm.app _),
        Scheme.Hom.ker_eq_bot_of_isIso]
    exact IsIso.of_isIso_comp_left (L.obj.annihilator hL).subschemeι f
  · intro h
    let N := (InvertibleSheaf.pullback (inv f)).obj L
    have : SheafOfModules.isInvertible S ((pushforward f).obj L.obj) := by
      have e : N.obj ≅ (pushforward f).obj L.obj :=
        (inv f).pullbackIsoPushforwardInv.app L.obj ≪≫
          eqToIso (by rw [IsIso.inv_inv])
      exact (SheafOfModules.isInvertible S).prop_of_iso e N.property
    exact (f.graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom ⟨L.obj⟩).mpr this

end AlgebraicGeometry.Scheme.Hom
