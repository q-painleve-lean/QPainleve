/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Center.Independent
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.RootPowers

/-!
# Independent centres for a toric period

Over an uncountable algebraically closed field extension of a countable base ring, there exist
algebraically independent unit center tuples realizing generic toric period characters.
-/

public section

open Multiplicative TauCeti.SplitTorus QPainleve.CharacterTorus.Period

namespace QPainleve.Toric

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]
  (b : Module.Basis (Fin 2) ℤ N) (v : ι → N)
  (d : LinearMap.ker (Fintype.linearCombination ℤ v))

/-- Over any uncountable field containing a countable base, an isotropic
nonzero relation admits an independent tuple satisfying (G). Evaluation at
this tuple embeds the entire localized coordinate ring into the field. -/
theorem exists_independent_centers (k K : Type*) [CommRing k] [Countable k]
    [Field K] [Uncountable K] [Algebra k K] [FaithfulSMul k K]
    (hd : d ≠ 0) (hQ : relationNorm b v d = 0) :
    ∃ (t : ι → Kˣ) (f : CenterRing k v d (relationRoots (hN := ⟨b⟩) v) →ₐ[k] K),
      AlgebraicIndependent k (fun i ↦ (t i : K)) ∧
      ¬ IsOfFinOrder (periodMap v t (ofAdd d)) ∧
      AvoidsRootPowers b v t (periodMap v t (ofAdd d)) ∧
      Function.Injective f ∧ (centerPointsEquiv k v d (relationRoots (hN := ⟨b⟩) v) f).val = t := by
  let : Nonempty (Module.Basis (Fin 2) ℤ N) := ⟨b⟩
  have h : 0 ∉ excluded d (relationRoots v) := zero_notMem_excluded hd (relationNorm b v) hQ
    (fun _ hx ↦ ne_of_eq_of_ne ((mem_relationRoots_iff v b _).mp hx) (by decide))
  obtain ⟨f, hf⟩ := (exists_injective_centerPoint_iff (k := k) v K).mpr h
  obtain ⟨hq, hr⟩ := (admissible_iff_avoidsRootPowers b v d _).mp
    (centerPointsEquiv k v d (relationRoots (hN := ⟨b⟩) v) f).property
  exact ⟨_, f, (centerRing_injective_iff v h f).mp hf, hq, hr, hf, rfl⟩

end QPainleve.Toric
