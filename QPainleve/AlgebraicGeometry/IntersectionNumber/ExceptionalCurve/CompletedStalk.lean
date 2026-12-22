/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.HilbertFunction
public import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.LocalContraction
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Thickening
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic

/-!
# The completed local ring of an exceptional contraction

The Hilbert function of an exceptional curve's thickenings identifies the
completed local base of a contraction with a power series ring in two variables.
Tau Ceti's `quotientMaximalIdealPowRingEquiv` identifies the quotients of the local
base by powers of its maximal ideal with the functions on the thickenings.

## References

* The Stacks Project, [Lemma 54.16.3](https://stacks.math.columbia.edu/tag/0C2K)
  and [Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
-/

public section

open CategoryTheory IsLocalRing Limits Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {E : X.IdealSheafData}

local notation "Y" => (Spec (CommRingCat.of R))
local notation "𝔪" => maximalIdeal R
local notation "𝔫" => ofIdealTop (Ideal.map
  (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R)))) (maximalIdeal R))

private theorem finrank_quotient_pow_of_exceptional_thickening
    (hE : E.IsExceptionalCurveOfFirstKind) (e : projectiveLine k ≅ E.subscheme)
    [e.hom.IsOver (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    [IsIso f.appTop] (hI : (𝔫).comap f = E) (hU : (𝔫).support.compl ≤ f.isoLocus) (n : ℕ) :
    Module.finrank k (R ⧸ 𝔪 ^ (n + 1)) = (n + 2).choose 2 := by
  let Z := (E ^ (n + 1)).subscheme
  let i := (E ^ (n + 1)).subschemeι
  let : Algebra k Γ(Z, ⊤) := ((Z.baseRingToStructurePresheaf k).app (op ⊤)).hom.toAlgebra
  let q := hE.quotientMaximalIdealPowRingEquiv f hI hU (n + 1)
  have hbase (c : k) : q (algebraMap k (R ⧸ 𝔪 ^ (n + 1)) c) = algebraMap k Γ(Z, ⊤) c := by
    have hf : (i ≫ f) ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Z ↘ Spec (.of k) := by
      simpa only [specOverSpec_over] using comp_over (i ≫ f) (Spec (.of k))
    have hg : CommRingCat.ofHom (algebraMap k R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫ (i ≫ f).appTop =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (Z ↘ Spec (.of k)).appTop := by
      rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Scheme.Hom.comp_appTop, hf]
    rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
      CommRingCat.hom_ofHom, Scheme.Modules.baseRingToGlobalSections_apply]
    refine (hE.quotientMaximalIdealPowRingEquiv_mk f hI hU (n + 1) _).trans ?_
    have hc := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hg) c
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      RingHom.comp_apply] using hc
  have h₀ : Module.finrank k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 0) = 1 := by
    rw [← Scheme.Hom.finrank_cohomology_trivial_of_isIso e.hom k 0,
      projectiveLine.finrank_cohomology_zero_trivial]
  have : FiniteDimensional k (Cohomology (InvertibleSheaf.trivial E.subscheme).obj 0) :=
    Module.finite_of_finrank_eq_succ h₀
  rw [(AlgEquiv.ofCommutes q hbase).toLinearEquiv.finrank_eq,
    ← (trivialCohomologyZeroBaseLinearEquiv k Z).finrank_eq,
    hE.finrank_cohomology_zero_trivial_thickening k (n + 1), h₀, mul_one]

/-- If pullback along a proper exceptional contraction over a Noetherian local `k`-algebra
identifies global functions, its completed local base is the two-variable formal power
series ring over `k`.
The variables map to the images of generators of the maximal ideal of the original local ring. -/
theorem exists_algEquiv_mvPowerSeries_of_exceptional_thickenings
    (hE : E.IsExceptionalCurveOfFirstKind) (e : projectiveLine k ≅ E.subscheme)
    [e.hom.IsOver (Spec (.of k))] (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f]
    [IsIso f.appTop] (hI : (𝔫).comap f = E) (hU : (𝔫).support.compl ≤ f.isoLocus) :
    ∃ (φ : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion 𝔪 R) (x : Fin 2 → R),
      Ideal.span (Set.range x) = 𝔪 ∧
        ∀ i, φ (MvPowerSeries.X i) = algebraMap R (AdicCompletion 𝔪 R) (x i) := by
  apply AdicCompletion.exists_algEquiv_mvPowerSeries_of_finrank_quotient_pow
  exact finrank_quotient_pow_of_exceptional_thickening hE e f hI hU

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
