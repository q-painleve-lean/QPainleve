/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.BaseChange
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat

/-!
# Scalar extension of a surjective cut of primitive rays

The principal parts of each ray are flat by translation of its initial
grade. This keeps both the reference intersection and the initial grades
finite projective on recomputing them after any change of coefficients.
-/

public section

open Module Submodule TauCeti

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (S : Type*) [Ring S] [Algebra R S]

attribute [local instance] Submodule.extendedGroup

include ha hex he hu in
/-- Surjectivity and finite projectivity of the reference kernel survive
arbitrary scalar extension. Only flatness of the initial grades is needed. -/
theorem surjective_finite_projective_filtrationDiagonal_baseChange [Finite ι]
    (hp : ∀ i, Module.Flat R ((P i 0).Subquotient (P i 1)))
    (hs : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)] :
    let Q i j := (P i j).baseChange S
    Function.Surjective (filtrationDiagonal Q d) ∧
      Module.Finite S (intersectionStep Q d) ∧ Projective S (intersectionStep Q d) := by
  apply surjective_finite_projective_filtrationDiagonal_baseChange_of_flat S _ hs
  intro i
  have ht (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  exact flat_quotient_of_lattice_shifts (ha i) (hex i) ht (hu i)

end QPainleve.IntegralTorus
