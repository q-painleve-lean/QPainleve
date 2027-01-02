/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Laurent
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Projective

/-!
# Comparing punctured completion lattices across reference cuts

When the period beginning at `l` is finite projective over the coefficients,
the transported punctured completion lattice at cut `l` identifies with the
expanded projective lattice at any reference cut `n`, making the lattice
independent of the choice of reference cut.
-/

public noncomputable section

open scoped PowerSeries
open Polynomial AdicCompletion TauCeti

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace QPainleve

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : {i // 0 < b i})
    (hex : ⨆ n, F i n = ⊤) (n l : ℤ)
    [Module.Finite R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]
    [Module.Projective R⟦X⟧ (AdicCompletion (Ideal.span {(X : R[X])}) (positiveStep ha hs i l))]

/-- For an exhaustive row, the lattice from the completed model agrees
with the lattice obtained by expanding all sections at any reference cut. -/
theorem map_puncturedCompletionLattice_eq_positiveStepLaurentLattice :
    (puncturedCompletionLattice R ↥(positiveStep ha hs i l)).map
      (positiveStepExpansionEquiv ha hs i l n) =
      positiveStepLaurentLattice ha hs hz i hex n l := by
  apply ProjectiveLattice.toSubmodule_injective
  rw [ProjectiveLattice.toSubmodule_map, toSubmodule_puncturedCompletionLattice,
    toSubmodule_positiveStepLaurentLattice_eq_positiveStepPuncturedSubmodule,
    positiveStepPuncturedSubmodule_def]

/-- The projective lattice at every step is independent of the reference
cut. Neither reference completion is required to be finite. -/
@[simp] theorem map_positiveStepLaurentLattice (k : ℤ) :
    (positiveStepLaurentLattice ha hs hz i hex n l).map (positiveStepExpansionEquiv ha hs i n k) =
      positiveStepLaurentLattice ha hs hz i hex k l := by
  rw [← map_puncturedCompletionLattice_eq_positiveStepLaurentLattice,
    ← map_puncturedCompletionLattice_eq_positiveStepLaurentLattice,
    ← ProjectiveLattice.map_trans, positiveStepExpansionEquiv_trans]

end QPainleve
