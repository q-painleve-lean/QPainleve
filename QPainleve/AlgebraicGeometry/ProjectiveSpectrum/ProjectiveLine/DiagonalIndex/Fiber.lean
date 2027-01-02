/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Pullback
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.BaseChange
import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Index
import QPainleve.LinearAlgebra.Quotient.Diagonal.Subtype.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Fibre degree of a bundle presented by two systems of principal parts -/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap TensorProduct LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]

local notation "π" => baseChangeProjection R K
local notation "𝒪(" A ")" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) 1)
  inferInstance : InvertibleSheaf (projectiveLine A))
local notation "p₀" => PrimeSpectrum.comap (algebraMap R K) (⊥ : PrimeSpectrum K)

/-- The Euler characteristic of a field fibre is the fibre degree of
the original bundle twisted by one. -/
theorem eulerCharBelow_pullback_eq_fiberDegree_twist_one
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    eulerCharBelow K (projectiveLine K) ((pullback π).obj E.obj) 2 =
      fiberDegree (𝒪(R) ⊙ₗ E) p₀ := by
  rw [fiberDegree_comap_bot, ← FiniteLocallyFreeSheaf.pullback_obj_obj,
    eulerCharBelow_eq_degree_twist_one]
  refine FiniteLocallyFreeSheaf.degree_congr K ?_
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (tensorIso (pullbackBaseChangeProjectionTwistingSheafIso R K 1).symm
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E))) ≪≫
      Functor.Monoidal.μIso (pullback π) (𝒪(R)).obj E.obj

namespace PolynomialLattices

attribute [local instance] Submodule.extendedGroup

variable {M : Type u} [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] (L : PolynomialLattices R M)
    {ι : Type*} [Finite ι] (A : ι → Submodule R M) (p : ι → Prop)
    (hu : ∀ x, (∀ i, p i → x ∈ A i) ↔ x ∈ L.chart 0)
    (hv : ∀ x, (∀ i, ¬p i → x ∈ A i) ↔ x ∈ L.chart 1)
    (su : Function.Surjective (LinearMap.pi fun i : Subtype p ↦ (A i.val).mkQ))
    (sv : Function.Surjective (LinearMap.pi fun i : {i // ¬p i} ↦ (A i.val).mkQ))

local notation "Δ" => LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange K (A i))

include hu hv su sv in
/-- The diagonal of the extended rows has finite kernel and cokernel.
Its index is the fibre degree of the glued bundle twisted by one,
even if the full diagonal over the original ring is not onto. -/
theorem finite_and_index_pi_mkQ_baseChange_eq_fiberDegree :
    Module.Finite K (ker Δ) ∧
    Module.Finite K ((∀ i, (K ⊗[R] M) ⧸ (A i).baseChange K) ⧸ range Δ) ∧
    (Δ).index = fiberDegree (𝒪(R) ⊙ₗ L.bundle) p₀ := by
  have := isFiniteLocallyFree_pullback π L.bundle.property
  obtain ⟨hk, hc, he⟩ := finite_and_index_eq_eulerCharBelow_of_equiv
    ((pullback π).obj L.bundle.obj) Δ (L.cohomologyZeroPullbackEquivKer K A p hu hv su sv)
      (L.cokernelEquivCohomologyOnePullback K A p hu hv su sv)
  exact ⟨hk, hc, he.trans (eulerCharBelow_pullback_eq_fiberDegree_twist_one K L.bundle)⟩

include hu hv in
/-- At a surjective cut, the degree is the stalk rank of the intersection.
Finiteness suffices: the polynomial lattices already force the intersection
to be flat, and the rank may vary between components of the base. -/
theorem fiberDegree_twist_one_eq_rankAtStalk
    (hs : Function.Surjective (LinearMap.pi fun i ↦ (A i).mkQ))
    [Module.Finite R ↥(⨅ i, A i)] (z : PrimeSpectrum R) :
    fiberDegree (𝒪(R) ⊙ₗ L.bundle) z = (Module.rankAtStalk ↥(⨅ i, A i) z : ℤ) := by
  let k := z.asIdeal.ResidueField
  have hz : PrimeSpectrum.comap (algebraMap R k) ⊥ = z :=
    (PrimeSpectrum.residueField_comap z).le ⟨⊥, rfl⟩
  have h₀ := ((Submodule.surjective_pi_mkQ_iff_subtype A p).mp hs).1
  have h₁ := ((Submodule.surjective_pi_mkQ_iff_subtype A (fun i ↦ ¬p i)).mp hs).1
  have := L.flat_pi_quotient A p hu hv h₀ h₁
  have hi := Submodule.isPure_iInf_of_surjective_pi_mkQ hs
  have := L.finite_projective_laurent.2
  have : Module.Flat R M := Module.Flat.trans R R[T;T⁻¹] M
  have := hi.flat_of_flat
  let e := Submodule.iInfEquivOfEq k
    (Submodule.baseChange_iInf_of_surjective_pi_mkQ k A hs) (hi.lTensor_injective k)
  have he := (L.finite_and_index_pi_mkQ_baseChange_eq_fiberDegree k A p hu hv h₀ h₁).2.2
  rw [index_of_surjective (Submodule.surjective_pi_mkQ_baseChange k A hs),
    ker_pi, iInf_congr fun i ↦ Submodule.ker_mkQ ((A i).baseChange k), ← e.finrank_eq] at he
  rw [← hz, ← he, ← Module.rankAtStalk_baseChange, Module.rankAtStalk_eq_finrank_of_free]
  rfl

end PolynomialLattices

end TauCeti.AlgebraicGeometry.projectiveLine
