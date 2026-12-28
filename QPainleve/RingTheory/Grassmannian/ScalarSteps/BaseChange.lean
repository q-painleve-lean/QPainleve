/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Exchange
public import TauCeti.RingTheory.Grassmannian.BaseChange

/-! # Base change of the exchange correspondence and its unique solutions -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {T : End R M} {a b : R}

variable (S : Type*) [CommRing S] [Algebra R S]

private theorem baseChange_shift (T : End R M) (a : R) :
    (T - a • 1).baseChange S = T.baseChange S - algebraMap R S a • 1 := by
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one,
    algebraMap_smul]

/-- Every solution of the incidence conditions survives arbitrary base change. -/
theorem HasScalarSteps.baseChange {P : G(s, M; R)} (hp : P.HasScalarSteps T a b) :
    (P.baseChange S).HasScalarSteps (T.baseChange S) (algebraMap R S a) (algebraMap R S b) := by
  rw [iff_range_ker] at hp ⊢
  rw [← baseChange_shift, ← baseChange_shift, toSubmodule_baseChange, range_baseChange]
  refine ⟨Submodule.baseChange_mono _ hp.1, ?_⟩
  rw [le_ker_iff_map, ← Submodule.baseChange_map,
    le_ker_iff_map.mp hp.2, Submodule.baseChange_bot]

namespace CanExchange

/-- Images of endomorphisms commute with extension as submodules even when
kernels do not. This makes the exchange criterion stable under pullback. -/
theorem baseChange (h : CanExchange T a b r s) :
    CanExchange (T.baseChange S) (algebraMap R S a) (algebraMap R S b) r s := by
  rw [iff_isUnit_or_range] at h ⊢
  rcases h with hu | ⟨P, he⟩ | ⟨Q, he⟩
  · exact Or.inl (map_sub (algebraMap R S) a b ▸ hu.map (algebraMap R S))
  · exact Or.inr (Or.inl ⟨P.baseChange S, by
      rw [← baseChange_shift, range_baseChange, he, toSubmodule_baseChange]⟩)
  · exact Or.inr (Or.inr ⟨Q.baseChange S, by
      rw [← baseChange_shift, range_baseChange, he, toSubmodule_baseChange]⟩)

variable [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r) (h : CanExchange T a b r s)

/-- Exchanging the two steps commutes with arbitrary scalar extension. -/
theorem exchange_baseChange (P : {P : G(s, M; R) // P.HasScalarSteps T a b}) :
    (h.exchange hd P).val.baseChange S =
      ((h.baseChange S).exchange (fun p ↦ (rankAtStalk_baseChange p).trans (hd _))
        ⟨P.val.baseChange S, P.property.baseChange S⟩).val := by
  have hd' := fun p ↦ (rankAtStalk_baseChange (M := M) (S := S) p).trans (hd _)
  exact ((h.baseChange S).existsUnique hd' (P.property.baseChange S)).unique
    ((h.exchange hd P).property.baseChange S) ((h.baseChange S).exchange hd'
      ⟨P.val.baseChange S, P.property.baseChange S⟩).property

end CanExchange

end Module.Grassmannian
