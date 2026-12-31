/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Relations
import QPainleve.LinearAlgebra.Dual.BaseChange
import TauCeti.LinearAlgebra.Prod.Pi

/-!
# Families of extra equations on a solution line

Use the sum of the dual images for an arbitrary family of maps.
For a finite family this is exactly the presentation obtained by
stacking the equations. No comparison map for an infinite product
occurs in the criterion over a test algebra.
-/

public section

open scoped TensorProduct
open Module TauCeti Submodule

universe u

namespace LinearMap

variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    {P : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    [∀ i, Projective R (P i)] (d : M →ₗ[R] N) (e : ∀ i, M →ₗ[R] P i)
    (S : Type u) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "D" => (Dual R M ⧸ (range d.dualMap ⊔ ⨆ i, range (dualMap (e i))))

/-- Over the original line locus the augmented Fitting ideal is the sum
of the contents of the images of the solution line. -/
theorem map_fittingIdeal_sup_iSup_range_dualMap [Module.Invertible S (S ⊗[R] C)] :
    Ideal.map (algebraMap R S) (fittingIdeal R D 0) =
      ⨆ i, ((ker (d.baseChange S)).map ((e i).baseChange S)).minorsIdeal 1 := by
  apply eq_of_forall_ge_iff
  intro J
  rw [map_fittingIdeal_range_dualMap_sup_le_iff, iSup_le_iff]
  simp_rw [forall_mem_iSup_range_dualMap_baseChange_iff, minorsIdeal_one_le_iff_le_smul_top,
    map_le_iff_le_comap, IsMemLE.le_iff_mem_imp_mem, mem_comap]
  exact ⟨fun h i x hx ↦ h x hx i, fun h _ hx i ↦ h i hx⟩

/-- For a finite family of extra equations, the same computation gives
the zeroth Fitting ideal of the cokernel of the dual of the stacked system. -/
theorem map_fittingIdeal_coker_dualMap_prod_pi [Finite ι] [Module.Invertible S (S ⊗[R] C)] :
    Ideal.map (algebraMap R S)
        (fittingIdeal R (Dual R M ⧸ range (d.prod (pi e)).dualMap) 0) =
      ⨆ i, ((ker (d.baseChange S)).map ((e i).baseChange S)).minorsIdeal 1 := by
  rw [range_dualMap_prod_pi, map_fittingIdeal_sup_iSup_range_dualMap]

variable (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)

include hd

/-- A family of further equations cuts out exactly the bases on which
the original line exists and satisfies every equation. -/
theorem fittingIdeal_sup_iSup_range_dualMap_le_ker_iff :
    fittingIdeal R D 0 ≤ RingHom.ker (algebraMap R S) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) ∧
        ∀ i, ker (d.baseChange S) ≤ ker ((e i).baseChange S) := by
  rw [fittingIdeal_range_dualMap_sup_le_ker_iff d _ S hd]
  apply and_congr_right
  intro _
  simp_rw [← Ideal.mem_bot, forall_mem_iSup_range_dualMap_baseChange_iff, bot_smul,
    mem_bot, IsMemLE.le_iff_mem_imp_mem, mem_ker]
  exact ⟨fun h i x hx ↦ h x hx i, fun h _ hx i ↦ h i hx⟩

end LinearMap
