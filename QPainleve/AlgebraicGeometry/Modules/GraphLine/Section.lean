/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-! # A sheaf on the graph of a section remembers the section -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} (s t : SplitEpi f)

variable [IsSeparated f]

/-- An isomorphism between the direct image of a line on a section
and any module pushed forward from another section forces equality
of the sections over the original base. -/
theorem eq_of_iso_pushforward_line (L : InvertibleSheaf S) {M : S.Modules}
    (e : (pushforward s.section_).obj L.obj ≅ (pushforward t.section_).obj M) :
    s = t := by
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  have := t.section_.isClosedImmersion_of_comp_eq_id t.id
  ext
  exact ((t.section_.ker_le_ker_iff_of_comp_eq_id s.section_ t.id s.id).mp
    (s.section_.ker_le_of_iso_pushforward_line L t.section_ e)).symm

end AlgebraicGeometry.Scheme.Hom
