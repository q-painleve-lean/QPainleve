/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseIdeal
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Criterion
import QPainleve.AlgebraicGeometry.Modules.Pushforward

/-! # The direct image line of a family of point sheaves -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

variable (f : X ⟶ S) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsProper ((M.annihilator hM).subschemeι ≫ f)]

include hM

/-- For a family with geometric fibres given by lines on sections,
relative flatness is exactly the missing condition for the direct
image to be a line bundle. No choice of a global section is needed. -/
theorem isInvertible_pushforward_iff_flat_of_geometric_graph_lines
    (h : M.HasGeometricGraphLines f) :
    isInvertible S ((pushforward f).obj M) ↔ M.IsFlatOver f := by
  have := M.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  have := h.isThickening_support
  rw [← isVectorBundleOfRank_one, isVectorBundleOfRank_pushforward_iff f M hM 1]
  refine and_iff_left ?_
  intro K _ _ g
  obtain ⟨σ, L, ⟨e⟩⟩ := (M.hasGeometricGraphLines_iff f).mp h K g
  rw [isVectorBundleOfRank_one]
  exact (isInvertible _).prop_of_iso
    ((pushforward (Limits.pullback.snd f g)).mapIso e ≪≫
      ((Limits.pullback.snd f g).pushforwardSectionIso σ).app L.obj).symm L.property

end AlgebraicGeometry.Scheme.Modules
