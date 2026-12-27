/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.CharacterTorus.Center.Independent
public import QPainleve.Geometry.Toric.CharacterTorus.RootPowers

/-! # Independent centres for a toric period -/

public section

open Multiplicative TauCeti.SplitTorus QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)
  (d : LinearMap.ker (Fintype.linearCombination ℤ v))

local notation "roots" => Set.ofPred (fun x ↦ relationNorm b v x = 2)

/-- On the norm-two locus the character localization encodes precisely
infinite order of the null period and avoidance of all its powers. -/
theorem admissible_iff_avoidsRootPowers {K : Type*} [Field K] (t : ι → Kˣ) :
    Admissible d roots (periodMap v t) ↔
      ¬ IsOfFinOrder (periodMap v t (ofAdd d)) ∧
        AvoidsRootPowers b v t (periodMap v t (ofAdd d)) := by
  rw [admissible_iff, avoidsRootPowers_iff_of_field]
  simp only [Set.mem_ofPred_eq, Subgroup.mem_zpowers_iff, not_exists, ne_comm]

/-- Over any uncountable field containing a countable base, an isotropic
nonzero relation admits an independent tuple satisfying (G). Evaluation at
this tuple embeds the entire localized coordinate ring into the field. -/
theorem exists_independent_centers (k K : Type*) [CommRing k] [Countable k]
    [Field K] [Uncountable K] [Algebra k K] [FaithfulSMul k K]
    (hd : d ≠ 0) (hQ : relationNorm b v d = 0) :
    ∃ (t : ι → Kˣ) (f : CenterRing k v d roots →ₐ[k] K),
      AlgebraicIndependent k (fun i ↦ (t i : K)) ∧
      ¬ IsOfFinOrder (periodMap v t (ofAdd d)) ∧
      AvoidsRootPowers b v t (periodMap v t (ofAdd d)) ∧
      Function.Injective f ∧ (centerPointsEquiv k v d roots f).val = t := by
  have h : 0 ∉ excluded d roots := zero_notMem_excluded hd (relationNorm b v) hQ
    (fun _ hx ↦ ne_of_eq_of_ne hx (by decide))
  obtain ⟨f, hf⟩ := (exists_injective_centerPoint_iff (k := k) v K).mpr h
  have : IsDomain k := Function.Injective.isDomain (algebraMap k K)
    (FaithfulSMul.algebraMap_injective k K)
  obtain ⟨hq, hr⟩ := (admissible_iff_avoidsRootPowers b v d _).mp
    (centerPointsEquiv k v d roots f).property
  exact ⟨_, f, (centerRing_injective_iff v h f).mp hf, hq, hr, hf, rfl⟩

end QPainleve.Toric
