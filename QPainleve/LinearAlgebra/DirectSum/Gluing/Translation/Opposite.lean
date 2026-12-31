/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Orbit
import QPainleve.LinearAlgebra.DirectSum.Gluing.Recovery
import QPainleve.Algebra.Module.Filtration.Opposite
import QPainleve.Order.OppositeChains
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Order.SuccPred.Int

/-!
# Recovering opposite chains from a single submodule and its shift

For two opposite chains moved together by `F`, glue copies of their common
intersection at zero. Injectivity needs no covering hypothesis. Surjectivity
requires exhaustiveness of the two chains and covering across a single cut.
-/

public noncomputable section

open scoped Pointwise
open Module LinearMap.GeneralLinearGroup Set Submodule

namespace QPainleve.DirectSum.Gluing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : ℤ → Submodule R M} {F : (End R M)ˣ}
    (hP : ∀ i, F • P i = P (i + 1)) (hQ : ∀ i, F • Q i = Q (i + 1))
    (hp : Antitone P) (hq : Monotone Q)
    (hs : P 1 ⊔ Q 0 = ⊤) (he : ⨆ i, P i = ⊤) (he' : ⨆ i, Q i = ⊤)

local notation "H" => (P 0 ⊓ Q 0 : Submodule R M)
local notation "K" => H ⊓ F • H
local notation "l" => Submodule.inclusion (inf_le_left : K ≤ H)
local notation "r" => shiftBack H F
local notation "V" => (fun _ : ℤ ↦ (H : Type _))
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V _root_.id (· + 1) L D
local notation "ι" => vertex V _root_.id (· + 1) L D
local notation "B" => vertexSpan V _root_.id (· + 1) L D
local notation "π" => assembleOrbit H F

include hP hQ

private theorem matching (i : ℤ) : F ^ i • H = P i ⊓ Q i := by
  change generalLinearEquiv R M (F ^ i) • H = _
  rw [map_zpow]
  exact zpow_smul_inf_of_shift (F := toLinearEquiv F) hP hQ i

include hs in
private theorem covers (i : ℤ) : P (i + 1) ⊔ Q i = ⊤ := by
  simpa only [add_comm 1 i, zero_add] using
    sup_eq_top_of_shift (F := toLinearEquiv F) hP hQ hs i

include hp hq

/-- Opposite monotonicity ensures there are no relations beyond adjacent overlaps. -/
theorem injective_assembleOrbit_of_opposite : Function.Injective (π) := by
  rw [injective_assembleOrbit_iff]
  simp only [matching hP hQ]
  have h := matching hP hQ 1
  rw [zpow_one] at h
  rw [h]
  exact hp.biSup_inf_le_of_mem_upperBounds hq (fun _ hk ↦ hk) (by decide)

/-- The edge at each index recovers the full intersection across that cut. -/
theorem map_assembleOrbit_range_edge_of_opposite (i : ℤ) :
    (edge V _root_.id (· + 1) L D i).range.map (π) = P (i + 1) ⊓ Q i := by
  rw [map_assembleOrbit_range_edge, matching hP hQ, matching hP hQ, inf_inf_inf_comm,
    inf_eq_right.mpr (hp (by omega)), inf_eq_left.mpr (hq (by omega))]

/-- For shifted opposite chains, covering at zero and the two exhaustion
conditions are necessary and sufficient for reconstruction. -/
theorem bijective_assembleOrbit_iff_of_opposite :
    Function.Bijective (π) ↔ P 1 ⊔ Q 0 = ⊤ ∧ (⨆ i, P i = ⊤) ∧ (⨆ i, Q i = ⊤) := by
  have h := bijective_assemble_iff_of_opposite hp hq
  rw [Function.Bijective, and_iff_right (injective_assemble_of_opposite hp hq),
    ← LinearMap.range_eq_top, range_assemble] at h
  rw [Function.Bijective, and_iff_right (injective_assembleOrbit_of_opposite hP hQ hp hq),
    ← LinearMap.range_eq_top, range_assembleOrbit]
  simp only [matching hP hQ]
  exact h.trans (and_congr_left' ⟨fun hh ↦ hh 0, covers hP hQ⟩)

include hs

/-- A finite interval of translates fills the mixed intersection at its endpoints. -/
theorem map_assembleOrbit_vertexSpan_Icc_of_opposite {i j : ℤ} (h : i ≤ j) :
    (B (Icc i j)).map (π) = P i ⊓ Q j := by
  rw [map_assembleOrbit_vertexSpan]
  simp only [matching hP hQ]
  exact (hp.inf_eq_biSup_Icc hq (covers hP hQ hs) h).symm

include he' in
/-- The right tail starting at `i` recovers the decreasing chain. -/
theorem map_assembleOrbit_vertexSpan_Ici_of_opposite (i : ℤ) :
    (B (Ici i)).map (π) = P i := by
  rw [map_assembleOrbit_vertexSpan]
  simp only [matching hP hQ]
  exact (hp.eq_biSup_Ici_inf hq (covers hP hQ hs) he' i).symm

include he in
/-- The opposite tail ending at `i` recovers the increasing chain. -/
theorem map_assembleOrbit_vertexSpan_Iic_of_opposite (i : ℤ) :
    (B (Iic i)).map (π) = Q i := by
  rw [map_assembleOrbit_vertexSpan]
  simp only [matching hP hQ]
  exact (hq.eq_biSup_Iic_inf hp (covers hP hQ hs) he i).symm

/-- Recover the ambient module by gluing integer copies of the intersection at zero. -/
def orbitEquivOfOpposite : W ≃ₗ[R] M :=
  oppositeEquivOfCopies hp hq (covers hP hQ hs) he he' V L D
    (fun i ↦ (toLinearEquiv (F ^ i)).ofSubmodules H (P i ⊓ Q i) (matching hP hQ i))
    (by
      intro i x
      change F ^ i • (l x).val = F ^ (i + 1) • (r x).val
      rw [← assembleOrbit_vertex, ← assembleOrbit_vertex]
      exact congrArg (π) (vertex_left_eq_vertex_right V _root_.id (· + 1) L D i x))
    (by
      intro i y hy
      change y ∈ P (i + 1) ⊓ Q i at hy
      rw [← map_assembleOrbit_range_edge_of_opposite hP hQ hp hq] at hy
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hy
      refine ⟨x, ?_⟩
      rw [edge_apply]
      exact (assembleOrbit_vertex H F i (l x)).symm)

local notation "e" => orbitEquivOfOpposite hP hQ hp hq hs he he'

@[simp] theorem orbitEquivOfOpposite_vertex (i : ℤ) (x : H) :
    e (ι i x) = F ^ i • x.val := by
  unfold orbitEquivOfOpposite
  exact oppositeEquivOfCopies_vertex hp hq (covers hP hQ hs) he he' V L D _ _ _ i x

@[simp] theorem orbitEquivOfOpposite_toLinearMap : (e).toLinearMap = π := by
  apply hom_ext
  intro i x
  rw [LinearEquiv.coe_toLinearMap, orbitEquivOfOpposite_vertex, assembleOrbit_vertex]

@[simp] theorem orbitEquivOfOpposite_symm_zpow_smul (i : ℤ) (x : H) :
    (e).symm (F ^ i • x.val) = ι i x :=
  (e).symm_apply_eq.mpr (orbitEquivOfOpposite_vertex hP hQ hp hq hs he he' i x).symm

end QPainleve.DirectSum.Gluing
