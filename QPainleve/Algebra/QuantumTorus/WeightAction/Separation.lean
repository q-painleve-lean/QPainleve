/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import QPainleve.Algebra.Module.Filtration.Separation
public import QPainleve.Algebra.Module.Filtration.GeometricSeparation
import QPainleve.Algebra.MonoidAlgebra.Twisted.Invariant

/-!
# Joint separation for representations of the oriented quantum torus

A rank-two oriented lattice supplies a pair of monomials commuting
up to the parameter. No choice of basis or distinguished ray enters
the hypotheses for separation.
-/

public section

open Module TauCeti Multiplicative Submodule
open TwistedMonoidAlgebra (of map_character_map_inv_character)

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

section

variable {ι R M : Type*} [CommRing R] {q : Rˣ} [AddCommGroup M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)
    {F : ι → ℤ → Submodule R M} {v : ι → N}

/-- Joint separation over a base on which the parameter has infinite
order at all maximal ideals, provided one intersection is Noetherian. -/
theorem iInf_iInf_eq_bot
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, (F i j).map (ρ (of (ofAdd m))) ≤ F i (j + m (v i)))
    (l : ι → ℤ) [IsNoetherian R (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  have hm (m : Dual ℤ N) := (Module.End.isUnit_iff _).mp (isUnit_map_ofAdd ρ m)
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  have he (m : Dual ℤ N) (i : ι) (j : ℤ) :
      (F i j).map (ρ (of (ofAdd m))) = F i (j + m (v i)) := by
    refine le_antisymm (hF m i j) ?_
    have hneg := hF (-m) i (j + m (v i))
    rw [LinearMap.neg_apply, add_neg_cancel_right, ofAdd_neg] at hneg
    have hinv := map_character_map_inv_character ρ (ofAdd m)⁻¹ (F i (j + m (v i)))
    rw [inv_inv] at hinv
    exact hinv.ge.trans (Submodule.map_mono hneg)
  exact iInf_iInf_eq_bot_of_twisted_shifts (b := fun i ↦ a (v i)) (u := fun i ↦ b (v i))
    hq (hm a) (hm b)
    (fun x _ ↦ DFunLike.congr_fun hab x) (he a) (he b) l

end

variable {ι R M : Type*} [CommSemiring R] {q : Rˣ} [AddCommMonoid M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)
    {F : ι → ℤ → Submodule R M} {v : ι → N}

/-- Joint separation at a field-valued point with parameter of infinite
order and a finite-dimensional intersection at one tuple of bounds.
All intersections are taken after extending the steps. -/
theorem iInf_iInf_baseChange_eq_bot {K : Type*} [Field K] [Algebra R K]
    (hq : ¬ IsOfFinOrder (algebraMap R K (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, (F i j).map (ρ (of (ofAdd m))) ≤ F i (j + m (v i)))
    (l : ι → ℤ) [Module.Finite K (intersectionStep (fun i j ↦ (F i j).baseChange K) l)] :
    (⨅ i, ⨅ j, (F i j).baseChange K) = ⊥ := by
  have hm (m : Dual ℤ N) := (Module.End.isUnit_iff _).mp (isUnit_map_ofAdd ρ m)
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  exact iInf_iInf_baseChange_eq_bot_of_twisted_shifts
    (b := fun i ↦ a (v i)) (u := fun i ↦ b (v i))
    hq ((LinearEquiv.ofBijective _ (hm a)).baseChange R K M M).injective.injOn
    ((LinearEquiv.ofBijective _ (hm b)).baseChange R K M M).injective.injOn
    (fun x ↦ DFunLike.congr_fun hab x) (hF a) (hF b) l

end QPainleve.IntegralTorus
