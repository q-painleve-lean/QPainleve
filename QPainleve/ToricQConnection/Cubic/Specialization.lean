/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Roots
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# Specialization of the spectral cubic

All calculations commute with arbitrary change of scalars. In particular
one can specialize across the locus where two marked roots coincide.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic

variable {R S T : Type*}

section Semiring

variable [Semiring R] [Semiring S] [Semiring T] (f : R →+* S)

@[simp] theorem map_offset (k : R) : (offset k).map f = offset (f k) := by
  simp [offset_def]

namespace Equation

variable (P : Equation R)

/-- Apply a ring homomorphism to each coefficient. -/
def map : Equation S := ⟨f ∘ P.a, f ∘ P.b, f ∘ P.c⟩

@[simp] theorem map_a : (P.map f).a = f ∘ P.a := by rfl

@[simp] theorem map_b : (P.map f).b = f ∘ P.b := by rfl

@[simp] theorem map_c : (P.map f).c = f ∘ P.c := by rfl

@[simp] theorem map_id : P.map (RingHom.id R) = P := by
  ext <;> simp

@[simp] theorem map_map (g : S →+* T) : (P.map f).map g = P.map (g.comp f) := by
  ext <;> simp

/-- Specializing the two-variable equation amounts to specializing its
three coefficient vectors. -/
@[simp] theorem map_polynomial :
    P.polynomial.map (mapRingHom f) = (P.map f).polynomial := by
  rw [polynomial_eq_toPoly, polynomial_eq_toPoly, ← Cubic.map_toPoly]
  simp only [Cubic.map, coe_mapRingHom, map_one, map_degreeLTEquiv_symm, map_a, map_b, map_c]

@[simp] theorem map_value (x z : R) :
    f (P.value x z) = (P.map f).value (f x) (f z) := by
  rw [value_def, value_def, ← map_mapRingHom_evalEval, map_polynomial]

end Equation

end Semiring

variable [Ring R] [Ring S] (f : R →+* S) in
@[simp] theorem map_ordinate (k : R) (x y : Rˣ) :
    f (ordinate k x y) = ordinate (f k) (Units.map f x) (Units.map f y) := by
  simp [ordinate_def]

variable [CommRing R] [CommRing S] (f : R →+* S)

@[simp] theorem map_normFromRoots (k : R) {ι : Type*} [Fintype ι] (p : ι → R) :
    (normFromRoots k p).map f = normFromRoots (f k) (f ∘ p) := by
  simp [normFromRoots_def, ← Lagrange.nodal_eq, Function.comp_def]

namespace Equation

variable (P : Equation R)

@[simp] theorem map_norm (k : R) :
    (P.norm k).map f = (P.map f).norm (f k) := by
  simp only [norm_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_offset, map_degreeLTEquiv_symm, map_a, map_b, map_c]

variable (k : Rˣ) (N : R[X])

/-- The parameter of the pencil specializes with the coefficients,
including for an input polynomial with incompatible endpoints. -/
@[simp] theorem map_reconstruct (t : R) :
    (reconstruct k N t).map f = reconstruct (Units.map f k) (N.map f) (f t) := by
  ext i <;> fin_cases i <;> simp [reconstruct_def, coeff_map, map_ofNat]

/-- Specialization commutes with the interpolation formula. -/
@[simp] theorem map_through (x y : Rˣ) :
    (through k N x y).map f =
      through (Units.map f k) (N.map f) (Units.map f x) (Units.map f y) := by
  simp [through_def]

end Equation

end QPainleve.ToricQConnection.Cubic
