/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve

/-!
# Exceptional curves of point blowups

The conormal bundle of the exceptional line of a regular two-dimensional point blowup is its
twisting sheaf `𝒪(1)`, by Tau Ceti's `exists_blowupExceptionalIsoProjectiveLine_of_closedPoint`.
Dually, the normal bundle is `𝒪(-1)`.

## References

* [The Stacks Project, Lemma 54.3.1](https://stacks.math.columbia.edu/tag/0AGQ).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The exceptional divisor of the blowup of a closed point with two-dimensional regular
local ring is a projective line over its residue field. The restriction of the exceptional
ideal along this isomorphism is the conormal bundle `𝒪(1)`, and its dual is the normal bundle
`𝒪(-1)`. -/
theorem exists_iso_projectiveLine_pullback_exceptionalIdeal_of_closedPoint
    (p : X) (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) :
    let I := (X.fromSpecResidueField p).ker
    let E := I.comap I.blowupToBase
    ∃ e : projectiveLine (X.residueField p) ≅ E.subscheme,
      IsPullback (e.hom ≫ E.subschemeι)
        (projectiveLine (X.residueField p) ↘ Spec (.of (X.residueField p)))
        I.blowupToBase (X.fromSpecResidueField p) ∧
      let κ : Type u := X.residueField p
      let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule κ (Fin 2 → κ)
      let L := (InvertibleSheaf.pullback (e.hom ≫ E.subschemeι)).obj
        I.isEffectiveCartier_comap_blowupToBase.toInvertibleSheaf
      Nonempty (L.obj ≅ Proj.twistingSheaf 𝒜 1) ∧
        Nonempty (L.dual.obj ≅ Proj.twistingSheaf 𝒜 (-1)) := by
  obtain ⟨e, he, hL⟩ := exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  refine ⟨e, he, hL, (projectiveLine.nonempty_iso_twistingSheaf_iff _ _ (-1)).mpr ?_⟩
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.inv_mk,
    LineBundleClass.eulerDegree_inv_of_isIntegral,
    LineBundleClass.eulerDegree_mk, (projectiveLine.nonempty_iso_twistingSheaf_iff _ _ 1).mp hL]

end AlgebraicGeometry.Scheme.IdealSheafData
