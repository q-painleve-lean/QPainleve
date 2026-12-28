/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.Basic
public import QPainleve.LinearAlgebra.End.TwistedFiber
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Action

/-!
# Finite representations of the oriented quantum torus

Two monomials with commutator the deformation parameter obstruct
finite representations, including subquotients of infinite ones.
-/

public section

open Module TauCeti Multiplicative Submodule
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

section

variable {R : Type*} [CommSemiring R] {q : Rˣ}

/-- Some pair of monomials commutes up to exactly the given unit, in
every algebra receiving the quantum torus. -/
theorem exists_twisted_monomials {A : Type*} [Semiring A] [Algebra R A]
    (ρ : OrientedTorus o hN q →ₐ[R] A) :
    ∃ a b : Dual ℤ N, ρ (of (ofAdd a)) * ρ (of (ofAdd b)) =
      (q : R) • (ρ (of (ofAdd b)) * ρ (of (ofAdd a))) := by
  have := Module.finite_of_finrank_eq_succ hN
  let e := finBasisOfFinrankEq ℤ N hN
  refine ⟨o.intersectionForm (e 0), e.coord 0, ?_⟩
  rw [← map_mul, oriented_boundary_mul, map_smul, map_mul]
  simp

/-- Each monomial acts bijectively on any representation. -/
theorem bijective_monomial {M : Type*} [AddCommMonoid M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M) (a : Dual ℤ N) :
    Function.Bijective (ρ (of (ofAdd a))) :=
  (Module.End.isUnit_iff _).mp ((TwistedMonoidAlgebra.isUnit_of
    (α := orientedFactor o hN q) (ofAdd a)).map ρ)

end

variable {R M : Type*} [CommRing R] {q : Rˣ} [AddCommGroup M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)

include ρ in
/-- A finite free torus representation over a domain forces the order
of the parameter to divide the rank. -/
theorem pow_finrank_eq_one [IsDomain R] [Module.Free R M] [Module.Finite R M] :
    q ^ finrank R M = 1 := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact LinearMap.pow_finrank_eq_one_of_twisted_commute
    (bijective_monomial ρ a).injective (bijective_monomial ρ b).injective
    (fun x ↦ DFunLike.congr_fun hab x)

include ρ in
/-- A finite representation is zero when the parameter has infinite
order in all closed fibres. -/
theorem subsingleton_of_finite [Module.Finite R M]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R))) :
    Subsingleton M := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  exact LinearMap.subsingleton_of_twisted_commute hq (bijective_monomial ρ a).surjective
    (bijective_monomial ρ b).surjective (fun x ↦ DFunLike.congr_fun hab x)

/-- If two invariant submodules give a finite subquotient then the
numerator is contained in the denominator. The ambient representation
may be infinite. -/
theorem le_of_finite_subquotient {P Q : Submodule R M} [Module.Finite R (P.Subquotient Q)]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R)))
    (hP : ∀ a, P ≤ P.comap (ρ a)) (hQ : ∀ a, Q ≤ Q.comap (ρ a)) :
    P ≤ Q :=
  Subquotient.subsingleton_iff.mp
    (subsingleton_of_finite (Subquotient.action ρ hP hQ) hq)

end QPainleve.IntegralTorus
