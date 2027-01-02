/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Fiber
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Fiber

/-! # Fibre degrees of the transverse family at arbitrary cuts -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Module Submodule LaurentPolynomial
open AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Fintype ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "A" => fun i ↦ P i (c i)
local notation "pos" => fun i ↦ 0 < x (v i)

local notation "h₀" =>
  forall_mem_iff_mem_transverseLattices_chart_zero ha hex hD hq he hu hf hp hx hb c
local notation "h₁" =>
  forall_mem_iff_mem_transverseLattices_chart_one ha hex hD hq he hu hf hp hx hb c
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)

local notation "𝒪₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1)
  inferInstance : InvertibleSheaf (projectiveLine R))

/-- The twisted transverse bundle has degree equal to the reference rank
minus the signed sum of the crossed grade ranks. In particular this
computes its degree at the connection cut even when that diagonal fails
to be surjective. No global constancy of any rank is required. -/
theorem fiberDegree_transverseBundle_twist_one (p : PrimeSpectrum R) :
    fiberDegree (𝒪₁ ⊙ₗ transverseBundle ha hex hD hq he hu hf hp hx hb c) p =
      (rankAtStalk (intersectionStep P d) p : ℤ) -
        ∑ i, (c i - d i) * (rankAtStalk ((P i 0).Subquotient (P i 1)) p : ℤ) := by
  let K := p.asIdeal.ResidueField
  have hpoint : PrimeSpectrum.comap (algebraMap R K) ⊥ = p :=
    (PrimeSpectrum.residueField_comap p).le ⟨⊥, rfl⟩
  have hit := (finite_and_index_at_point_of_isRayEquivariant ha he hex
    (fun i ↦ isPrimitive_def.mp (hu i)) hf (fun i ↦ by have := hp i; infer_instance)
    hD inferInstance inferInstance c K).2.2
  erw [hpoint, filtrationDiagonal_def] at hit
  obtain ⟨su, sv⟩ := surjective_pi_mkQ_of_transverse he ha hD hb c
  let := act
  have := tower
  have hdeg := ((L).finite_and_index_pi_mkQ_baseChange_eq_fiberDegree K A pos h₀ h₁ su sv).2.2
  rw [hpoint] at hdeg
  exact hdeg.symm.trans hit

end QPainleve.IntegralTorus
