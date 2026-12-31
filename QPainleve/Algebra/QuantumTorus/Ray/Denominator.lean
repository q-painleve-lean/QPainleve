/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Submodule.PolynomialDenominators
import QPainleve.Algebra.Module.Filtration.Denominator.UnitConstant
import QPainleve.Algebra.Module.Filtration.Grade.Lattice

/-! # Polynomial denominators for a character horizontal to a ray -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {u : N} {x : Dual ℤ N}

/-- A horizontal character admits polynomial denominators at every cut
of a specified primitive row with finite initial grade. -/
theorem IsRayEquivariant.hasPolynomialDenominators {G : ℤ → Submodule R M}
    (hg : IsRayEquivariant a u G) (hx : x u = 0)
    (ha : Antitone G) (hex : (⨆ j, G j) = ⊤)
    (hd : ∃ d : Dual ℤ N, d u = 1)
    (hf : Module.Finite R ((G 0).Subquotient (G 1))) (r : ℤ) :
    (G r).HasPolynomialDenominators (a (of (ofAdd x))) := by
  refine hasPolynomialDenominators_of_finite_grades ha hex (fun j _ ↦ ?_) (fun j _ ↦ ?_)
  · have hm : (G j).map (a (of (ofAdd x))) = G j :=
      ((isRayEquivariant_def _ _ _).mp hg x j).trans
        (by rw [hx, add_zero])
    exact ⟨hm.le, hm.ge.trans le_sup_left⟩
  · obtain ⟨e⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := G)
      (fun m ↦ (exists_ray_shift (v := fun _ : Unit ↦ u) (F := fun _ ↦ G)
        (fun _ ↦ hg) m).imp fun _ h ↦ h.1 ()) hd j
    exact Module.Finite.equiv e

end QPainleve.IntegralTorus
