/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.FittingIdeal.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.FittingIdeal.Projective.Basic
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-! # Minors and split maps on modules of constant rank -/

public section

open Module Function LinearMap

namespace Module

open scoped TensorProduct
open TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The Fitting ideal in degree k is the unit ideal exactly when at most
k generators are needed on each closed fibre. -/
theorem fittingIdeal_eq_top_iff_forall_finrank_fiber_le (k : ℕ) :
    fittingIdeal R M k = ⊤ ↔ ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (I.ResidueField ⊗[R] M) ≤ k := by
  simp_rw [← not_lt, ← fittingIdeal_le_iff_lt_finrank]
  rw [← not_iff_not, ← ne_eq, Ideal.ne_top_iff_exists_maximal]
  simp only [not_forall, not_not, exists_prop]

end Module

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Projective R M]
    {k : ℕ}

/-- The ideal of minors detects rank of the image in the ambient fibre.
The fibre of the submodule itself need not embed. -/
theorem minorsIdeal_le_prime_iff (P : Submodule R M) (p : Ideal R) [p.IsPrime]
    [FiniteDimensional p.ResidueField (P.baseChange p.ResidueField)] :
    P.minorsIdeal k ≤ p ↔ finrank p.ResidueField (P.baseChange p.ResidueField) < k := by
  rw [← minorsIdeal_eq_bot_iff_finrank_lt, minorsIdeal_baseChange,
    Ideal.map_eq_bot_iff_le_ker, Ideal.ker_algebraMap_residueField]

/-- A rank lower bound on each closed fibre can be checked by a single ideal. -/
theorem minorsIdeal_eq_top_iff (P : Submodule R M)
    [hf : ∀ (m : Ideal R) [m.IsMaximal],
      FiniteDimensional m.ResidueField (P.baseChange m.ResidueField)] :
    P.minorsIdeal k = ⊤ ↔ ∀ (m : Ideal R) [m.IsMaximal],
      k ≤ finrank m.ResidueField (P.baseChange m.ResidueField) := by
  constructor
  · intro h m hm
    rw [← not_lt, ← minorsIdeal_le_prime_iff, h, top_le_iff]
    exact hm.ne_top
  · intro h
    by_contra hn
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
    exact (not_lt.mpr (h m)) ((P.minorsIdeal_le_prime_iff m).mp hle)

/-- The unit minors of the whole module are determined by its rank function. -/
theorem minorsIdeal_top_eq_top_iff_forall_rankAtStalk_le [Module.Finite R M] :
    (⊤ : Submodule R M).minorsIdeal k = ⊤ ↔ ∀ p, k ≤ rankAtStalk (R := R) M p := by
  constructor
  · intro h p
    have := map_minorsIdeal_top_atPrime_eq_ite (M := M) (k := k) p
    by_contra! hlt
    rw [ite_eq_left hlt, h, Ideal.map_top] at this
    exact top_ne_bot this
  · intro h
    apply Ideal.eq_of_localization_maximal
    intro m hm
    rw [map_minorsIdeal_top_atPrime_eq_ite ⟨m, hm.isPrime⟩,
      ite_eq_right (h _).not_gt, Ideal.map_top]

end Submodule

namespace LinearMap

/-- A split injection on the left and a surjection on the right preserve
all determinantal ideals of a linear map, even between unrelated modules. -/
theorem minorsIdeal_range_comp_eq {R V M N W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]
    [AddCommMonoid W] [Module R W] {i : V →ₗ[R] M} {g : M →ₗ[R] V} {p : N →ₗ[R] W}
    (hg : LeftInverse g i) (hp : Surjective p) (C : W →ₗ[R] V) (k : ℕ) :
    (range (i ∘ₗ C ∘ₗ p)).minorsIdeal k = (range C).minorsIdeal k := by
  rw [range_comp, range_comp_of_range_eq_top C (range_eq_top.mpr hp),
    Submodule.minorsIdeal_map_of_leftInverse hg]

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Projective R N] (f : M →ₗ[R] N) {k : ℕ}

/-- Full target-size minors test surjectivity. -/
theorem minorsIdeal_range_eq_top_iff_surjective [Module.Finite R N]
    (hn : ∀ p, rankAtStalk (R := R) N p = k) :
    (range f).minorsIdeal k = ⊤ ↔ Surjective f := by
  constructor
  · intro h
    rw [surjective_iff_forall_surjective_lTensor_residueField]
    intro p
    have hh := ((range f).minorsIdeal_le_prime_iff (k := k) p.asIdeal).not
    rw [h, top_le_iff, ← range_baseChange, not_lt] at hh
    have ht := hn p
    rw [rankAtStalk_eq] at ht
    change Surjective (f.baseChange p.asIdeal.ResidueField)
    rw [← range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (ht.le.trans (hh.mp p.isPrime.ne_top)))
  · intro h
    rw [range_eq_top.mpr h, Submodule.minorsIdeal_top_eq_top_iff_forall_rankAtStalk_le]
    exact fun p ↦ (hn p).ge

/-- Full source-size minors test split injectivity. -/
theorem minorsIdeal_range_eq_top_iff_exists_leftInverse [Module.Finite R M] [Module.Flat R M]
    (hm : ∀ p, rankAtStalk (R := R) M p = k) :
    (range f).minorsIdeal k = ⊤ ↔ ∃ g : N →ₗ[R] M, g ∘ₗ f = id := by
  have hfin (m : Ideal R) [m.IsMaximal] :
      FiniteDimensional m.ResidueField ((range f).baseChange m.ResidueField) := by
    rw [← range_baseChange]
    infer_instance
  rw [Submodule.minorsIdeal_eq_top_iff _ (hf := hfin),
    exists_leftInverse_iff_forall_injective_lTensor_residueField]
  refine forall_congr' fun m ↦ forall_congr' fun h ↦ ?_
  have he := hm ⟨m, h.isPrime⟩
  rw [rankAtStalk_eq] at he
  rw [← range_baseChange, ← he]
  let g := f.baseChange m.ResidueField
  change finrank m.ResidueField (TensorProduct R m.ResidueField M) ≤
    finrank m.ResidueField (range g) ↔ Injective g
  rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
  have := g.finrank_range_add_finrank_ker
  omega

end LinearMap
