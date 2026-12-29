/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # A sheaf on the graph of a section remembers the section -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} (s t : SplitEpi f)

variable [IsClosedImmersion t.section_]

/-- An isomorphism between the direct image of a line on a section
and any module pushed forward from another section forces equality
of the sections over the original base. -/
theorem eq_of_iso_pushforward_line (L : InvertibleSheaf S) {M : S.Modules}
    (e : (pushforward s.section_).obj L.obj ≅ (pushforward t.section_).obj M) :
    s = t := by
  have := s.section_.isImmersion_of_comp_eq_id s.id
  -- The line has nonzero stalk at every point of the source. Its direct image
  -- forces the two sections to agree on points, so the first section is closed.
  have he : (s.section_ : S → X) = t.section_ := by
    funext x
    have hx : s.section_ x ∈ ((pushforward s.section_).obj L.obj).stalkSupport := by
      rw [mem_stalkSupport]
      have := mem_stalkSupport.mp (show x ∈ L.obj.stalkSupport by simp)
      exact (stalkPushforwardₛₗ_bijective s.section_ L.obj x
        s.section_.isEmbedding.isInducing).surjective.nontrivial
    rw [stalkSupport_eq_of_iso e, stalkSupport_pushforward _ t.section_.isClosedEmbedding] at hx
    obtain ⟨y, _, hy⟩ := hx
    have hxy := congrArg f hy
    rw [← comp_apply, t.id, ← comp_apply, s.id] at hxy
    exact (show y = x from hxy) ▸ hy.symm
  have : IsClosedImmersion s.section_ := .of_isPreimmersion _ (by
    rw [he]
    exact t.section_.isClosedEmbedding.isClosed_range)
  ext
  exact ((t.section_.ker_le_ker_iff_of_comp_eq_id s.section_ t.id s.id).mp
    (s.section_.ker_le_of_iso_pushforward_line L t.section_ e)).symm

end AlgebraicGeometry.Scheme.Hom
