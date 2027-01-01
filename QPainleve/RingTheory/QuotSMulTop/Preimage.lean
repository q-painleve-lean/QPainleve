/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.QuotSMulTop
import QPainleve.Algebra.Module.Submodule.Range

/-! # Scalar reduction of the preimage of a submodule -/

public section

open scoped Pointwise
open Submodule Function

namespace LinearMap

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] {r : R} (f : W →ₗ[R] M) {L : Submodule R M}
    (hw : Surjective (fun x : W ↦ r • x)) (hm : IsSMulRegular M r)
    (h : L ≤ range f ⊔ r • L)

local notation "g" => submoduleComap f L

include hw hm in
/-- Surjectivity of the scalar on the source and regularity on the target
suffice for injectivity modulo the scalar on any preimage. -/
theorem injective_quotSMulTop_map_submoduleComap (L : Submodule R M) :
    Injective (QuotSMulTop.map r (f.submoduleComap L)) := by
  apply QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr
  intro x hx
  obtain ⟨y, _, hy⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (mem_comap.mp hx)
  obtain ⟨z, hz⟩ := hw x
  have he : f z = y := by
    apply hm
    change r • f z = r • (y : M)
    change r • z = x at hz
    rw [← map_smul, hz]
    exact (congrArg Subtype.val hy).symm
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨⟨z, mem_comap.mpr (he.symm ▸ y.property)⟩, mem_top, Subtype.ext hz⟩

include hw hm h

/-- Approximation modulo a scalar identifies the reductions of the preimage
and the submodule. -/
theorem bijective_quotSMulTop_map_submoduleComap_of_le_range_sup_smul :
    Bijective (QuotSMulTop.map r g) := by
  refine ⟨f.injective_quotSMulTop_map_submoduleComap hw hm L,
    QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr ?_⟩
  apply Submodule.map_injective_of_injective L.subtype_injective
  rw [Submodule.map_sup, map_pointwise_smul, map_subtype_top, range_submoduleComap,
    map_subtype_submoduleOf, sup_comm, ← map_comap_eq]
  exact sup_map_comap_eq_of_le_sup_range f (L.smul_le_self_of_tower r) (by rwa [sup_comm])

/-- Approximation at the first order identifies the reductions at every
order, including the trivial order zero. -/
theorem bijective_quotSMulTop_map_submoduleComap (n : ℕ) :
    Bijective (QuotSMulTop.map (r ^ n) g) :=
  (hm.submodule L r).bijective_quotSMulTop_map_pow
    (f.bijective_quotSMulTop_map_submoduleComap_of_le_range_sup_smul hw hm h) n

end LinearMap
