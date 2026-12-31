/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Node.Basic

import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres
import QPainleve.AlgebraicGeometry.Blowup.Tower.Nodal.Canonical
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.Subdivision
import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.CommonRefinement
import QPainleve.Geometry.Toric.Algebraic.Surface.ProjectivePlane.Canonical
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.Tower.Nodal
import QPainleve.Geometry.Toric.Algebraic.BaseChange.FiniteType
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
local notation "D[" Φ "]" => Fan.boundaryIdealSheaf Φ F
local notation "K[" X "]" => LineBundleClass.mk (Scheme.canonicalBundle F X 2)

/-- The reduced toric boundary is anticanonical before a regular subdivision
of a complete rank-two fan exactly when it is anticanonical after it. -/
theorem IsSubdivision.canonicalClass_boundaryIdeal_iff (H : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hc : Φ.IsComplete)
    (hN : finrank ℤ N = 2)
    (hD : (D[Φ]).IsEffectiveCartier)
    (hE : (D[Ψ]).IsEffectiveCartier)
    [SmoothOfRelativeDimension 2 s[Φ]] [SmoothOfRelativeDimension 2 s[Ψ]] :
    LineBundleClass.mk hE.toInvertibleSheaf = K[X[Ψ]] ↔
      LineBundleClass.mk hD.toInvertibleSheaf = K[X[Φ]] := by
  let := hc.nonempty_cones
  let : Smooth s[Φ] := SmoothOfRelativeDimension.smooth 2 _
  let : IsNoetherian X[Φ] := isNoetherian_of_finiteType s[Φ]
  obtain ⟨_, _, T, e, hT, he, -⟩ :=
    H.exists_toric_subdivision_blowup_tower F hΦ hΨ hN
  have hB := H.radical_comap_boundaryIdealSheaf_of_iso F T.toBase e he
  have ht : e.hom ≫ T.toBase ≫ s[Φ] = s[Ψ] := by
    rw [← Category.assoc, he, finiteFanScheme_over F, finiteFanScheme_over F,
      FanHom.schemeMap_comp_finiteFanSchemeToSpec (R := F)]
  have hNodal : AtWorstNodalOfRelativeDimensionOne ((D[Φ]).subschemeι ≫ s[Φ]) := by
    rw [finiteFanScheme_over F]
    exact Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary F hΦ hc hN
  have hT' := (Φ.finiteFanScheme_over F).symm ▸ hT
  exact hT'.canonicalClass_radical_comap_toBase_iff_of_iso hD hNodal e ht hE hB

/-- The Cartier ideal of the reduced boundary on a complete regular toric
surface represents its canonical class. -/
theorem canonicalClass_boundaryIdeal (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (b : Basis (Fin 2) ℤ N) (hD : (D[Φ]).IsEffectiveCartier)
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
    exact rankTwo ▸ hp.smoothOfRelativeDimension_finiteFanSchemeToSpec F
  let : SmoothOfRelativeDimension 2 s[Ω] := by
    rw [finiteFanScheme_over F]
    exact rankTwo ▸ hΩ.smoothOfRelativeDimension_finiteFanSchemeToSpec F
  let hP := P.isEffectiveCartier_boundaryIdealSheaf F hp
  let hO := Ω.isEffectiveCartier_boundaryIdealSheaf F hΩ
  exact (H.canonicalClass_boundaryIdeal_iff F hΦ hΩ hc rankTwo hD hO).mp
    ((J.canonicalClass_boundaryIdeal_iff F hp hΩ cp rankTwo hP hO).mpr
      (mk_toInvertibleSheaf_boundaryIdeal_projectivePlane F b Φ.lattice hP))

end TauCeti.Toric.Fan
