/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Fan.Boundary.Node

import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Canonical
import QPainleve.Geometry.Toric.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.Fan.CommonRefinement
import QPainleve.Geometry.Toric.Fan.ProjectiveSpace.Canonical
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Nodal
import QPainleve.Geometry.Toric.BaseChange.FiniteType
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# The anticanonical boundary of a complete regular surface fan

The ideal of the reduced toric boundary represents the canonical class.
The plane calculation extends to every complete regular surface fan by
passing to a common regular subdivision and comparing the reduced total
transforms under the two nodal blowup towers.
-/

public section

open AlgebraicGeometry CategoryTheory Module QPainleve
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (F : Type u) [Field F] [PerfectField F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

local notation "S" => Spec (CommRingCat.of F)
local notation "X[" Φ "]" => Fan.finiteFanScheme F Φ
local notation "s[" Φ "]" => (X[Φ] ↘ S)
local notation "D[" Φ "," h "]" => Fan.toricBoundaryIdeal F Φ (Fan.IsComplete.nonempty_cones h)
local notation "K[" X "]" => LineBundleClass.mk (canonicalBundle F X 2)

/-- The reduced toric boundary is anticanonical before a regular subdivision
of a complete rank-two fan exactly when it is anticanonical after it. -/
theorem IsSubdivision.canonicalClass_boundaryIdeal_iff (H : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hc : Φ.IsComplete)
    (hN : finrank ℤ N = 2)
    (hD : (D[Φ,hc]).IsEffectiveCartier)
    (hE : (D[Ψ,H.isComplete_iff.mpr hc]).IsEffectiveCartier)
    [SmoothOfRelativeDimension 2 s[Φ]] [SmoothOfRelativeDimension 2 s[Ψ]] :
    LineBundleClass.mk hE.toInvertibleSheaf = K[X[Ψ]] ↔
      LineBundleClass.mk hD.toInvertibleSheaf = K[X[Φ]] := by
  let := hc.nonempty_cones
  let : Smooth s[Φ] := SmoothOfRelativeDimension.smooth 2 _
  let : IsNoetherian X[Φ] := isNoetherian_of_finiteType s[Φ]
  obtain ⟨_, _, T, e, hT, he, -⟩ :=
    H.exists_toric_subdivision_blowup_tower F hΦ hΨ hc.nonempty_cones hN
  have hB := H.radical_comap_toricBoundaryIdeal_of_iso F
    (H.isComplete_iff.mpr hc).nonempty_cones hc.nonempty_cones T.toBase e he
  have ht : e.hom ≫ T.toBase ≫ s[Φ] = s[Ψ] := by
    rw [← Category.assoc, he, finiteFanScheme_over F, finiteFanScheme_over F,
      FanHom.finiteFanSchemeHom_comp_finiteFanSchemeToSpec F]
  have hNodal : AtWorstNodalOfRelativeDimensionOne ((D[Φ,hc]).subschemeι ≫ s[Φ]) := by
    rw [finiteFanScheme_over F]
    exact Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary F hΦ hc hN
  have hT' := (Φ.finiteFanScheme_over F).symm ▸ hT
  exact hT'.canonicalClass_radical_comap_toBase_iff_of_iso hD hNodal e ht hE hB

/-- The Cartier ideal of the reduced boundary on a complete regular toric
surface represents its canonical class. -/
theorem canonicalClass_boundaryIdeal (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) (hD : (D[Φ,hc]).IsEffectiveCartier)
    [SmoothOfRelativeDimension 2 s[Φ]] :
    LineBundleClass.mk hD.toInvertibleSheaf = K[X[Φ]] := by
  let P := projectiveSpace b Φ.lattice
  let hp := isRegular_projectiveSpace b Φ.lattice
  let cp := isComplete_projectiveSpace b Φ.lattice
  let rankTwo := (finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  obtain ⟨Ω, H, J, hΩ⟩ :=
    (FanEquiv.refl P).exists_common_regular_subdivision_of_complete hΦ hp hc cp b
  let co := H.isComplete_iff.mpr hc
  let := cp.nonempty_cones
  let := co.nonempty_cones
  let : SmoothOfRelativeDimension 2 s[P] := by
    rw [finiteFanScheme_over F]
    exact rankTwo ▸ P.smoothOfRelativeDimension_finiteFanSchemeToSpec F hp
  let : SmoothOfRelativeDimension 2 s[Ω] := by
    rw [finiteFanScheme_over F]
    exact rankTwo ▸ Ω.smoothOfRelativeDimension_finiteFanSchemeToSpec F hΩ
  let hP := P.isEffectiveCartier_boundaryIdeal F hp cp rankTwo
  let hO := Ω.isEffectiveCartier_boundaryIdeal F hΩ co rankTwo
  exact (H.canonicalClass_boundaryIdeal_iff F hΦ hΩ hc rankTwo hD hO).mp
    ((J.canonicalClass_boundaryIdeal_iff F hp hΩ cp rankTwo hP hO).mpr
      (mk_toInvertibleSheaf_boundaryIdeal_projectivePlane F b Φ.lattice hP))

end TauCeti.Toric.Fan
