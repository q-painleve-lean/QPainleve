/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.BaseChange
public import QPainleve.RingTheory.Spectrum.Prime.LocallyConstant.FiberRing

/-!
# The open and closed locus of fixed rank and degree

The coefficient ring for a prescribed pair is a clopen factor of the
base ring. The universal property tests the bundle itself on the new
line and applies without a condition on nilpotents in the test algebra.

For the scalar extension of this factor to `S`, use
`(rankDegree E).tensorFiberRingEquiv (r, d) S (rankDegree_pullback E S)`.
It acts on pure tensors by `LocallyConstant.tensorFiberRingEquiv_tmul`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R))

local notation "Eₛ(" S ")" =>
  Functor.obj (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R S)) E

/-- Rank and degree of the fibres, bundled as a locally constant function. -/
def rankDegree : LocallyConstant (PrimeSpectrum R) (ℕ × ℤ) :=
  ⟨_, isLocallyConstant_fiberRank_prod_fiberDegree E⟩

@[simp]
theorem rankDegree_apply (p : PrimeSpectrum R) :
    rankDegree E p = (fiberRank E p, fiberDegree E p) := by rfl

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Pullback of a bundle pulls back its rank and degree function. -/
@[simp]
theorem rankDegree_pullback :
    rankDegree Eₛ(S) = (rankDegree E).comap
      ⟨PrimeSpectrum.comap (algebraMap R S), PrimeSpectrum.continuous_comap _⟩ := by
  ext p <;> simp

variable (r : ℕ) (d : ℤ)

/-- The coefficient map factors uniquely through the specified clopen
factor exactly when every fibre over the new base has the prescribed
rank and degree. -/
theorem nonempty_unique_algHom_rankDegree_fiberRing_iff :
    Nonempty (Unique ((rankDegree E).fiberRing (r, d) →ₐ[R] S)) ↔
      ∀ p : PrimeSpectrum S, fiberRank Eₛ(S) p = r ∧ fiberDegree Eₛ(S) p = d := by
  rw [LocallyConstant.nonempty_unique_algHom_fiberRing_iff]
  simp only [rankDegree_apply, Prod.mk.injEq, fiberRank_pullback, fiberDegree_pullback]

end TauCeti.AlgebraicGeometry.projectiveLine
