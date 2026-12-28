/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.RingTheory.Pure.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.ToricQConnection.Filtration.ScalarExtension
import QPainleve.ToricQConnection.Filtration.Descent

/-!
# Scalar extension and detection for weight filtrations
-/

public noncomputable section

open Submodule

namespace QPainleve.ToricQConnection

open TensorProduct

namespace HasWeightFiltration

universe w z

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}

/-- The two bilinear tests and all window conditions persist after any extension. -/
theorem baseChange (hp : HasWeightFiltration.{w} a wgt β p d q P)
    (S : Type w) [CommRing S] [Algebra R S] :
    HasWeightFiltration.{w} (L := fun l ↦ S ⊗[R] L l) (fun l ↦ (a l).baseChange₂ S) wgt β
      (fun i ↦ Module.Dual.baseChange S (p i)) d (Units.map (algebraMap R S) q)
      (fun i n ↦ (P i n).baseChange S) where
  toUniversalSteps := hp.toUniversalSteps.baseChange S
  homogeneous l i n := by
    rw [← baseChange_top (A := S) (R := R) (M := L l), ← baseChange_map₂, hp.homogeneous]
  scalar i n := by
    simpa only [← map_zpow, Units.coe_map] using!
      scalarDefect_le_baseChange S (a (β i)) (p i) (q ^ n : Rˣ)
        (P i n) (P i (n + 1)) (hp.scalar i n)

/-- Test the conditions over a faithfully flat extension without a choice of frames. -/
theorem of_baseChange {S : Type z} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    (hp : HasWeightFiltration.{max w z} (L := fun l ↦ S ⊗[R] L l)
      (fun l ↦ (a l).baseChange₂ S) wgt β (fun i ↦ Module.Dual.baseChange S (p i)) d
      (Units.map (algebraMap R S) q) (fun i n ↦ (P i n).baseChange S)) :
    HasWeightFiltration.{w} a wgt β p d q P where
  toUniversalSteps := UniversalSteps.of_baseChange (S := S) hp.toUniversalSteps
  homogeneous l i n := by
    apply baseChange_injective (A := S)
    rw [baseChange_map₂, baseChange_top, hp.homogeneous]
  scalar i n := by
    apply (scalarDefect_le_baseChange_iff S (Module.FaithfullyFlat.isPure_linearMap R S)
      _ _ _ _ _).mp
    simpa only [← map_zpow, Units.coe_map] using! hp.scalar i n

end HasWeightFiltration

end QPainleve.ToricQConnection
