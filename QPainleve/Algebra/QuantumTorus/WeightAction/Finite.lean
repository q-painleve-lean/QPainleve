/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Basic
public import QPainleve.LinearAlgebra.End.TwistedCommute.Fiber.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Action
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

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
  rw [LinearMap.det_comp]
  exact ((LinearMap.isUnit_det _ (isUnit_map_ofAdd ρ b)).mul
    (LinearMap.isUnit_det _ (isUnit_map_ofAdd ρ a))).isRegular.right

include ρ in
/-- A finite representation is zero when the parameter has infinite
order in all closed fibres. -/
theorem subsingleton_of_finite [Module.Finite R M]
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R))) :
    Subsingleton M := by
  obtain ⟨a, b, hab⟩ := exists_twisted_monomials ρ
  have hm (m : Dual ℤ N) := (Module.End.isUnit_iff _).mp (isUnit_map_ofAdd ρ m)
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

variable {ρ} {S : Submodule R M} (hs : ∀ l, S ∈ (ρ l).invtSubmodule)
    (hq : ∀ (m : Ideal R) [m.IsMaximal], ¬ IsOfFinOrder (algebraMap R m.ResidueField (q : R)))

include hs hq

/-- A finite invariant submodule vanishes at a parameter of infinite
order in every closed fibre. -/
theorem finite_submodule_iff_eq_bot_of_invariant :
    Module.Finite R S ↔ S = ⊥ := by
  refine ⟨fun hfin ↦ bot_unique ?_, fun hzero ↦ by rw [hzero]; infer_instance⟩
  exact le_of_finite_subquotient ρ (P := S) (Q := ⊥) hq hs (fun _ ↦ by simp)

/-- The same obstruction applies to finite quotients. The base need
not be Noetherian. -/
theorem finite_quotient_iff_eq_top_of_invariant :
    Module.Finite R (M ⧸ S) ↔ S = ⊤ := by
  refine ⟨fun hfin ↦ top_unique ?_, fun htop ↦ by rw [htop]; infer_instance⟩
  have := Module.Finite.equiv (subquotientEquivOfEqTop S rfl).symm
  exact le_of_finite_subquotient ρ (P := ⊤) (Q := S) hq
    (fun _ ↦ by simp) (fun l ↦ inf_le_right.trans (hs l))

end QPainleve.IntegralTorus
