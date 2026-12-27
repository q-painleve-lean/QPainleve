/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ElementaryModification
public import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Finite-position lattices over a formal disc

Write `X` for the local coordinate at the marked section. Take the smaller lattice as
the source, interchanging the roles of the two lattices for the opposite sign. Its
inclusion has elementary factors `X` and `1` in independent bases exactly when the
quotient is free over the base and annihilated by `X`.
-/

public section

open Module
open scoped PowerSeries

namespace PowerSeries

variable {R U M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup U] [AddCommGroup M]
  [Module R⟦X⟧ U] [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M]

/-- The two-sided elementary form of an injection over the formal disc. The rank bound
is a consequence of the quotient condition, even over a nonreduced local base. -/
theorem elementary_iff_diagonal {r : ℕ} (e : Basis (Fin r) R⟦X⟧ M)
    (f : U →ₗ[R⟦X⟧] M) (hf : Function.Injective f) (w : ℕ) :
    ((∀ y, (X : R⟦X⟧) • y ∈ LinearMap.range f) ∧
      Nonempty (Basis (Fin w) R (M ⧸ LinearMap.range f))) ↔
      w ≤ r ∧ ∃ (B : Basis (Fin w ⊕ Fin (r - w)) R⟦X⟧ M)
        (D : Basis (Fin w ⊕ Fin (r - w)) R⟦X⟧ U),
        (∀ j, f (D (.inl j)) = (X : R⟦X⟧) • B (.inl j)) ∧
        ∀ i, f (D (.inr i)) = B (.inr i) := by
  exact LinearMap.elementary_iff_diagonal (constantCoeffAlgHom R) X
    (fun _ ↦ by rw [constantCoeffAlgHom_apply, X_dvd_iff]) mul_X_injective e f hf w

end PowerSeries
