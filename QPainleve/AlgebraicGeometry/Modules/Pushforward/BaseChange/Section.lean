/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Composition
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Identity

/-! # Base change for a direct image along a section -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S X' S' : Scheme.{u}} {p : S' ⟶ S}

/-- Pasting the base change squares of a section and its projection recovers
the pullback of the canonical comparison with the identity. -/
@[reassoc] theorem pushforwardBaseChange_section {f : X ⟶ S} {f' : X' ⟶ S'} {q : X' ⟶ X}
    (s : SplitEpi f) (s' : SplitEpi f') (u : CommSq p s'.section_ s.section_ q)
    (w : CommSq q f' f p) (M : S.Modules) :
    (pushforwardBaseChange w).app ((pushforward s.section_).obj M) ≫
      (pushforward f').map ((pushforwardBaseChange u).app M) ≫
        (f'.pushforwardSectionIso s').hom.app ((pullback p).obj M) =
      (pullback p).map ((f.pushforwardSectionIso s).hom.app M) := by
  have h := pushforwardBaseChange_of_eq_id (u.vert_comp w) s.id s'.id M
  rw [Scheme.Hom.pushforwardSectionIso_hom_app, Scheme.Hom.pushforwardSectionIso_hom_app,
    ← pushforwardBaseChange_vert_comp_assoc, h,
    Functor.map_comp]

end AlgebraicGeometry.Scheme.Modules
