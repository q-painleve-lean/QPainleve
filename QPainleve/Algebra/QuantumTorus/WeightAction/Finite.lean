/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented
public import QPainleve.LinearAlgebra.End.TwistedCommute.Fiber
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

variable {R M : Type*} [CommRing R] {q : Rˣ} [AddCommGroup M] [Module R M]
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R M)

include ρ in
/-- A free torus representation over a commutative ring forces the order
of the parameter to divide the finite rank (zero in infinite rank). -/
theorem pow_finrank_eq_one [Module.Free R M] :
    q ^ finrank R M = 1 := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  refine LinearMap.pow_finrank_eq_one_of_twisted_commute_of_regular
    (B := ρ (of (ofAdd a))) (U := ρ (of (ofAdd b))) ?_ (fun x ↦ DFunLike.congr_fun hab x)
  have hm (m : Dual ℤ N) := (TwistedMonoidAlgebra.isUnit_of
    (α := orientedFactor o hN q) (ofAdd m)).map ρ
  rw [LinearMap.det_comp]
  exact ((LinearMap.isUnit_det _ (hm b)).mul (LinearMap.isUnit_det _ (hm a))).isRegular.right

include ρ in
/-- A finite representation is zero when the parameter has infinite
order in all closed fibres. -/
theorem subsingleton_of_finite [Module.Finite R M]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R))) :
    Subsingleton M := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  have hm (m : Dual ℤ N) := (Module.End.isUnit_iff _).mp
    ((TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o hN q) (ofAdd m)).map ρ)
  exact LinearMap.subsingleton_of_twisted_commute hq (hm a).surjective
    (hm b).surjective (fun x ↦ DFunLike.congr_fun hab x)

/-- A finite subquotient with invariant numerator and invariant intersection
vanishes, even if the ambient representation is infinite. -/
theorem le_of_finite_subquotient {P Q : Submodule R M} [Module.Finite R (P.Subquotient Q)]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R)))
    (hP : ∀ a, P ≤ P.comap (ρ a)) (hQ : ∀ a, P ⊓ Q ≤ Q.comap (ρ a)) :
    P ≤ Q :=
  Subquotient.subsingleton_iff.mp
    (subsingleton_of_finite (Subquotient.action ρ hP hQ) hq)

end QPainleve.IntegralTorus
