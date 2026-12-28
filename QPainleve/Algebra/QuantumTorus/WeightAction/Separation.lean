/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.Finite
public import QPainleve.Algebra.Module.Filtration.GeometricSeparation

/-!
# Joint separation for representations of the oriented quantum torus

A rank-two oriented lattice supplies a pair of monomials commuting
up to the parameter. No choice of basis or distinguished ray enters
the hypotheses for separation.
-/

public section

open Module TauCeti Multiplicative Submodule
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

variable {ι R M : Type*} [CommRing R] {q : Rˣ} [AddCommGroup M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)
    {F : ι → ℤ → Submodule R M} {v : ι → N}

/-- Joint separation over a base on which the parameter has infinite
order at all maximal ideals, provided one intersection is Noetherian. -/
theorem iInf_iInf_eq_bot
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, (F i j).map (ρ (of (ofAdd m))) = F i (j + m (v i)))
    (l : ι → ℤ) [IsNoetherian R (intersectionStep F l)] :
    (⨅ i, ⨅ j, F i j) = ⊥ := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  exact iInf_iInf_eq_bot_of_twisted_shifts (b := fun i ↦ a (v i)) (u := fun i ↦ b (v i))
    hq (bijective_monomial ρ a) (bijective_monomial ρ b)
    (fun x ↦ DFunLike.congr_fun hab x) (hF a) (hF b) l

/-- Joint separation at a field-valued point with parameter of infinite
order and a finite-dimensional intersection at one tuple of bounds.
All intersections are taken after extending the steps. -/
theorem iInf_iInf_baseChange_eq_bot {K : Type*} [Field K] [Algebra R K]
    (hq : ¬ IsOfFinOrder (algebraMap R K (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, (F i j).map (ρ (of (ofAdd m))) ≤ F i (j + m (v i)))
    (l : ι → ℤ) [Module.Finite K (intersectionStep (fun i j ↦ (F i j).baseChange K) l)] :
    (⨅ i, ⨅ j, (F i j).baseChange K) = ⊥ := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  exact iInf_iInf_baseChange_eq_bot_of_twisted_shifts
    (b := fun i ↦ a (v i)) (u := fun i ↦ b (v i))
    hq (bijective_monomial ρ a) (bijective_monomial ρ b)
    (fun x ↦ DFunLike.congr_fun hab x) (hF a) (hF b) l

end QPainleve.IntegralTorus
