/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat

/-! # Grades and principal parts along primitive equivariant rays -/

public section

open Module Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {A : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant A (v i) (P i))
    (hx : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) p = d i)

include ha he hx hu hf hp hd in
/-- Along each primitive ray the finite projective initial grade determines
the rank of every grade. Exhaustivity then gives flat principal parts. -/
theorem finite_projective_rankAtStalk_and_flat_of_rayEquivariant :
    (∀ i j, Module.Finite R ((P i j).Subquotient (P i (j + 1)))) ∧
    (∀ i j, Projective R ((P i j).Subquotient (P i (j + 1)))) ∧
    (∀ i j, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i j).Subquotient (P i (j + 1))) p = d i) ∧
    ∀ i j, Module.Flat R (M ⧸ P i j) := by
  have E i j := (nonempty_gradeEquiv_of_lattice_shifts (F := P i)
    (fun m ↦ (exists_ray_shift he m).imp fun _ h ↦ h.1 i) (hu i) j).some
  have Hf i j := Module.Finite.equiv (E i j)
  have Hp i j := Projective.of_equiv (E i j)
  have Hd i j (p : PrimeSpectrum R) : rankAtStalk ((P i j).Subquotient (P i (j + 1))) p = d i := by
    rw [← rankAtStalk_eq_of_equiv (E i j), hd]
  have hflat (i j) : Module.Flat R (M ⧸ P i j) :=
    flat_quotient_of_flat_grades (ha i) (hx i) fun k _ ↦ by
      have := Hp i k
      infer_instance
  exact ⟨Hf, Hp, Hd, hflat⟩

end QPainleve.IntegralTorus
