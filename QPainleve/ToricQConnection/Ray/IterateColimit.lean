/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Ray.Localization
public import QPainleve.Algebra.Module.LocalizedModule.Away.Iterate

/-!
# The torus module as the iterate colimit of the circuit

The identification is natural for circuit-intertwining linear maps, even
when the two rays use unrelated parameter algebras.
-/

public noncomputable section

open Module.End Module.End.IterateColimit

namespace QPainleve.ToricQConnection.LocalizedRay

variable {K R S V W : Type*} [Field K]
    [CommSemiring R] [Algebra K R] [CommSemiring S] [Algebra K S]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : LocalizedRay K R V)

theorem bijective_torusParameter_and_iterateColimit_map :
    Function.Bijective A.torusParameter ∧ Function.Bijective
      (map A.circuitMap A.torusParameter A.toTorus A.toTorus_comp_circuitMap.symm) := by
  let := A.baseModule
  let := A.baseTower
  let := A.torusModule
  let := A.torusTower
  refine (IsLocalizedModule.Away.iff_bijective_and_map_bijective A.parameter A.restriction
    A.circuitMap A.torusParameter A.toTorus A.toTorus_comp_circuitMap.symm ?_
    A.torusParameter_apply A.toTorus_apply).mp A.localized
  intro x
  rw [A.circuitMap_eq_lsmul, Algebra.lsmul_apply]

theorem exists_circuitMap_pow_eq {x y : A.vertex 0} (he : A.toTorus x = A.toTorus y) :
    ∃ n : ℕ, (A.circuitMap ^ n) x = (A.circuitMap ^ n) y := by
  apply of_eq_of_iff.mp
  apply A.bijective_torusParameter_and_iterateColimit_map.2.injective
  rw [map_of, map_of, he]

theorem exists_torusParameter_pow_mem_range (y : V) :
    ∃ n : ℕ, (A.torusParameter ^ n) y ∈ LinearMap.range A.toTorus :=
  (map_surjective_iff _ _ _ _).mp A.bijective_torusParameter_and_iterateColimit_map.2.surjective y

/-- The iterate colimit of the forward circuit recovers the torus module. -/
def iterateColimitEquiv : IterateColimit A.circuitMap ≃ₗ[K] V :=
  equivOfBijective A.toTorus A.toTorus_comp_circuitMap.symm
    A.bijective_torusParameter_and_iterateColimit_map.1 (fun _ _ ↦ A.exists_circuitMap_pow_eq)
    A.exists_torusParameter_pow_mem_range

theorem iterateColimitEquiv_def :
    A.iterateColimitEquiv = equivOfBijective A.toTorus A.toTorus_comp_circuitMap.symm
      A.bijective_torusParameter_and_iterateColimit_map.1 (fun _ _ ↦ A.exists_circuitMap_pow_eq)
      A.exists_torusParameter_pow_mem_range := (rfl)

@[simp] theorem iterateColimitEquiv_of (x : A.vertex 0) :
    A.iterateColimitEquiv (of A.circuitMap x) = A.toTorus x := by
  rw [iterateColimitEquiv_def, equivOfBijective_of]

@[simp] theorem pow_apply_iterateColimitEquiv_mk (n : ℕ) (x : A.vertex 0) :
    (A.torusParameter ^ n) (A.iterateColimitEquiv (IterateColimit.mk A.circuitMap n x)) =
      A.toTorus x := by
  rw [iterateColimitEquiv_def, pow_apply_equivOfBijective_mk]

variable (B : LocalizedRay K S W) (f : A.vertex 0 →ₗ[K] B.vertex 0)
    (hf : f ∘ₗ A.circuitMap = B.circuitMap ∘ₗ f)

/-- The map defined using polynomial localization agrees with the map on
iterate colimits, including at the higher stages. -/
@[simp] theorem mapTorus_iterateColimitEquiv (z : IterateColimit A.circuitMap) :
    mapTorus A B f hf (A.iterateColimitEquiv z) =
      B.iterateColimitEquiv (map A.circuitMap B.circuitMap f hf.symm z) := by
  obtain ⟨n, x, rfl⟩ := exists_eq_mk z
  apply (B.bijective_torusParameter_and_iterateColimit_map.1.injective.iterate n)
  rw [← FunLike.coe_pow_eq_iterate, map_mk, pow_apply_iterateColimitEquiv_mk,
    ← LinearMap.comp_apply, Module.End.commute_pow_left_of_commute
      (A.mapTorus_comp_torusParameter B f hf).symm n, LinearMap.comp_apply,
    pow_apply_iterateColimitEquiv_mk, mapTorus_toTorus]

end QPainleve.ToricQConnection.LocalizedRay
