/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel
public import QPainleve.RingTheory.Ideal.Geometric

/-! # The bound on solution dimensions over a test algebra -/

public section

open Module TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (S : Type u) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- The bound on the solution dimension only needs to hold at geometric
points of the test algebra, with no bound imposed away from its image. -/
theorem map_fittingIdeal_coker_dualMap_eq_top_iff (k : ℕ) :
    Ideal.map (algebraMap R S) (fittingIdeal R C k) = ⊤ ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
        [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ k := by
  simp_rw [finrank_ker_baseChange_eq_finrank_coker_dualMap, ← not_lt,
    ← fittingIdeal_map_eq_bot_iff_lt_finrank, Ideal.map_eq_bot_iff_le_ker]
  exact Ideal.map_eq_top_iff_forall_geometric _ _

variable (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

local notation "I" => fittingIdeal R C 0
local notation "L" => ker (d.baseChange S)

include hd

/-- On the test algebra, the bound on geometric solution dimensions
together with vanishing of the equations makes the dual cokernel a line. -/
theorem invertible_coker_dualMap_baseChange_of_geometric
    (h : I ≤ RingHom.ker (algebraMap R S)) :
    Module.Invertible S (Dual S (S ⊗[R] M) ⧸ range (d.baseChange S).dualMap) := by
  rw [invertible_iff_fittingIdeal, fittingIdeal_coker_dualMap_baseChange,
    fittingIdeal_coker_dualMap_baseChange, Ideal.map_eq_bot_iff_le_ker]
  exact ⟨(d.map_fittingIdeal_coker_dualMap_eq_top_iff S 1).mpr hd, h⟩

/-- The actual solution module on the closed locus is invertible. -/
theorem invertible_ker_baseChange_of_geometric (h : I ≤ RingHom.ker (algebraMap R S)) :
    Module.Invertible S (L) := by
  have := d.invertible_coker_dualMap_baseChange_of_geometric S hd h
  exact Module.Invertible.congr
    ((d.baseChange S).kerEquivDualCokerDualMap (Module.eval_apply_injective S)).symm

end LinearMap
