/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.Algebra.Module.Filtration.Polynomial.Fixed
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-! # Finite presentation on the vertical rows -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {x : Dual ℤ N}
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))

local notation "I" => {i // x (v i) = 0}

variable [Finite {i // x (v i) ≠ 0}]
    (ha : ∀ i, x (v i) ≠ 0 → Antitone (P i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ j, P i j = ⊤)
    (hu : ∀ i, 0 < x (v i) → ∃ m : Dual ℤ N, m (v i) = 1)
    (hf : ∀ i, 0 < x (v i) → Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, 0 < x (v i) → Projective R ((P i 0).Subquotient (P i 1)))
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)

include he hx ha hex hu hf hp H in
/-- The intersection on all zero-weight rows is finitely presented over
the Laurent ring and flat over the base. Only the moving rows need to be
exhaustive and decreasing. Neither stability nor distinct labels are needed. -/
theorem finitePresentation_and_flat_of_vertical
    (L : Submodule R[T;T⁻¹] M) (hL : L.restrictScalars R = ⨅ i : I, P i.val (c i.val)) :
    FinitePresentation R[T;T⁻¹] L ∧ Flat R L := by
  let := Module.compHom ↥L (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] ↥L
  have := IsScalarTower.to₁₂₄ R (Polynomial R) R[T;T⁻¹] ↥L
  let f : L →ₗ[R] M := L.subtype.restrictScalars R
  have hr : LinearMap.range f = ⨅ i : I, P i.val (c i.val) := by
    rw [← hL]
    exact (L.restrictScalars R).range_subtype
  have hshift i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  refine finitePresentation_and_flat_of_fixed_diagonal (p := fun i ↦ x (v i) = 0)
    (b := fun i ↦ x (v i.val)) f (fun _ _ h ↦ Subtype.ext h) hr H
    (fun i ↦ ha i i.property) (fun i ↦ hex i i.property)
    (fun i ↦ i.property) ?_ ?_ ?_ R[T;T⁻¹]
  · intro i n y
    rw [← IsScalarTower.algebraMap_smul R[T;T⁻¹], algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    change Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) y.val ∈ _ ↔ _
    rw [hx]
    exact (he i).smul_mem_iff x n y.val
  · intro i hi j _ _
    have := hf i hi
    exact finite_grade_of_lattice_shifts (F := P i) (hshift i) (hu i hi) j
  · intro i hi j _ _
    have := hp i hi
    exact projective_grade_of_lattice_shifts (F := P i) (hshift i) (hu i hi) j

end QPainleve.IntegralTorus
