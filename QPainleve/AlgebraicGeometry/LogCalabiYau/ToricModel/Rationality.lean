/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.ToricModel.Basic

import QPainleve.AlgebraicGeometry.AffineSpace.Dimension
import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Rationality

/-!
# Rationality from a toric presentation

A toric presentation furnishes a common birational resolution between the given smooth surface
(via a tower of nodal blowups) and a complete regular toric surface (via an ordered tower of
internal boundary blowups). Since every smooth toric surface is rational over its base field,
the ambient surface of any toric presentation is rational and hence integral.

## Main declarations

* `TauCeti.Toric.Fan.isRationalOver_of_ordered_towers`: rationality from a common resolution
  with an internal blow-up of a regular toric surface.
* `AlgebraicGeometry.Scheme.IdealSheafData.ToricPresentation.isRationalOver`,
  `ToricPresentation.isIntegral`, `HasToricPresentation.isRationalOver`, and
  `QPainleve.SurfacePair.isRationalOver_of_hasToricPresentation`.
-/

public section

open CategoryTheory TauCeti.Toric TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BlowupTower

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {K : Type u} [Field K] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N} {r : ℕ}
  {X : Scheme.{u}} {D : X.IdealSheafData}
  {s : X ⟶ Spec (.of K)} [SmoothOfRelativeDimension 2 s]

/-- A common resolution by a tower of ordered internal blowups of a regular toric
surface and a closed point tower over a smooth surface proves rationality of the latter. -/
theorem _root_.TauCeti.Toric.Fan.isRationalOver_of_ordered_towers
    {Φ : Fan i} [Nonempty Φ.cones] (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N)
    (ρ : Fin r → Φ.Ray) (u : Fin r → Kˣ) {W : Scheme.{u}} {d : ℕ} {T : BlowupTower X d W}
    (hT : IsClosedPointTower X T) (e : (Fan.internalBlowupTower K b ρ u).1 ≅ W)
    (he : e.hom ≫ T.toBase ≫ s = (Fan.internalBlowupTower K b ρ u).2.toTower.toBase ≫
      Φ.finiteFanSchemeToSpec K) : Scheme.IsRationalOver s := by
  let : Scheme.IsRationalOver (Φ.finiteFanSchemeToSpec K) :=
    Φ.finiteFanScheme_over K ▸
      (inferInstance : Scheme.IsRationalOver (Φ.finiteFanScheme K ↘ Spec (.of K)))
  have hdim : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanSchemeToSpec K) :=
    hdim ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec K
  exact (Fan.isClosedPointTower_internalBlowupTower K b ρ u).isRationalOver_of_common_resolution
    hT (s := Φ.finiteFanSchemeToSpec K) e.symm he

/-- A smooth surface admitting a toric presentation is rational. -/
theorem ToricPresentation.isRationalOver
    (P : D.ToricPresentation s b i r) : Scheme.IsRationalOver s := by
  let := P.complete.nonempty_cones
  exact Fan.isRationalOver_of_ordered_towers P.regular b P.rays P.parameters
    P.isNodal.isClosedPointTower P.iso P.iso_over

/-- The common resolution forces the original smooth surface to be integral. -/
theorem ToricPresentation.isIntegral (P : D.ToricPresentation s b i r) : IsIntegral X := by
  let : Smooth s := SmoothOfRelativeDimension.smooth 2 s
  exact P.isRationalOver.isIntegral_of_smooth

/-- A smooth surface admitting a toric presentation is rational, independently of the chosen
presentation. -/
theorem HasToricPresentation.isRationalOver (h : D.HasToricPresentation s b i) :
    Scheme.IsRationalOver s := by
  obtain ⟨_, ⟨P⟩⟩ := (hasToricPresentation_iff ..).mp h
  exact P.isRationalOver

/-- Integrality does not require the choice of a particular toric presentation. -/
theorem HasToricPresentation.isIntegral (h : D.HasToricPresentation s b i) : IsIntegral X := by
  obtain ⟨_, ⟨P⟩⟩ := (hasToricPresentation_iff ..).mp h
  exact P.isIntegral

end AlgebraicGeometry.Scheme.IdealSheafData

namespace QPainleve.SurfacePair

open AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {b : Module.Basis (Fin 2) ℤ N}

/-- A surface pair admitting a toric presentation has a rational underlying surface. -/
theorem isRationalOver_of_hasToricPresentation {P : SurfacePair K}
    (h : P.HasToricPresentation b i) :
    Scheme.IsRationalOver (P.surface ↘ Spec (CommRingCat.of K)) :=
  h.isRationalOver

end QPainleve.SurfacePair
