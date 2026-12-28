/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.NumberedPrime
public import QPainleve.AlgebraicGeometry.IdealSheaf.Boundary.Complexity
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Chow.NodalIntersection
import QPainleve.LinearAlgebra.BilinearForm.Cycle.Basic

/-!
# Nonnegative complexity of nodal boundary cycles

A nodal cycle on a smooth integral projective surface has at most two more components
than the Picard rank. The off-diagonal entries of the Picard intersection
matrix count the numbered nodes and give enough linearly independent classes.
The bound controls the number of fiber transformations in the ruled case of
[Gross, Hacking and Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
Proposition 1.3](https://arxiv.org/html/1106.4977v3#S1.Thmproposition3).
-/

public section

open CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open LineBundleClass

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- A numbered nodal Cartier cycle on a smooth integral projective surface over an
algebraically closed field has nonnegative complexity when its Picard group
has finite rank. -/
theorem exists_nat_hasBoundaryComplexity_of_nodalCycleNumbering
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (hr : Module.rank ℤ (Additive (LineBundleClass X)) < Cardinal.aleph0)
    (D : X.IdealSheafData) (hD : D.IsEffectiveCartier)
    [PrestableFamily (D.subscheme ↘ Spec (.of k))]
    {ι : Type v} {p : ι → (D.subscheme ↘ Spec (.of k)).smoothLocus}
    {n : ℕ} [NeZero n] (A : NodalCycleNumbering p n) :
    ∃ q : ℕ, D.HasBoundaryComplexity q := by
  let : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x ↦
    letI := isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of k)) x
    inferInstance
  let : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x) :=
    (X ↘ Spec (.of k)).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  let u := A.boundaryPrimeEquiv hD
  let q := D.boundaryPrimeEmbedding ∘ u
  let c : ZMod n → Additive (LineBundleClass X) := fun j ↦
    Additive.ofMul (primeDivisorClass (q j))
  have hpair : (Chow.intersectionBilinForm k X).HasCyclePairings c :=
    LinearMap.BilinForm.hasCyclePairings_iff.mpr fun _ _ hij ↦
      A.intersectionBilinForm_boundaryPrime_of_ne hD hij
  have hli := (Chow.intersectionBilinForm k X).linearIndependent_cycle_segment c hpair
  have hrank := hli.cardinal_lift_le_rank
  rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
    ← Cardinal.cast_toNat_of_lt_aleph0 hr, Cardinal.lift_natCast, Nat.cast_le] at hrank
  have hcard : D.boundaryPrimes.ncard = n := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr u, Nat.card_zmod]
  have hfin := Set.finite_coe_iff.mp (Finite.of_equiv _ u)
  refine ⟨Module.finrank ℤ (Additive (LineBundleClass X)) + 2 - n, ?_⟩
  rw [hasBoundaryComplexity_iff, hcard]
  refine ⟨hr, hfin, ?_⟩
  unfold Module.finrank
  omega

end AlgebraicGeometry.Scheme.IdealSheafData
