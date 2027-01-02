/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Fiber
public import QPainleve.ToricQConnection.Filtration.Opposite.Family
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Opposite

/-!
# Fibre degree after imposing vertical cuts

The Laurent module on the overlap is the intersection of the fixed
steps. Both charts impose only the moving rows. Polynomial denominators
clear the fixed steps simultaneously, so approximation at each end
survives the restriction. The degree calculation uses this description
of the two lattices and does not require the shift to preserve the
overlap module.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Function Module Submodule TensorProduct LaurentPolynomial
open AlgebraicGeometry
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type u} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {x : Dual ℤ N}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1))) (l : ι → ℤ)

local notation "I" => {i // x (v i) = 0}
local notation "J" => {i // x (v i) ≠ 0}
local notation "fixedRows" => (⨅ i : I, P (Subtype.val i) (l (Subtype.val i)))
local notation "movingRows" => fun i : J ↦ Submodule.comap (Submodule.subtype fixedRows)
  (P (Subtype.val i) (l (Subtype.val i)))
local notation "pos" => fun i : J ↦ 0 < x (v (Subtype.val i))
local notation "𝒪₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 1)
  inferInstance : InvertibleSheaf (projectiveLine R))

variable [Module R[T;T⁻¹] ↥(⨅ i : {i // x (v i) = 0}, P i.val (l i.val))]
    [IsScalarTower R R[T;T⁻¹] ↥(⨅ i : {i // x (v i) = 0}, P i.val (l i.val))]
    (L : PolynomialLattices R ↥(⨅ i : {i // x (v i) = 0}, P i.val (l i.val)))
    (h₀ : ∀ y : ↥(⨅ i : {i // x (v i) = 0}, P i.val (l i.val)),
      (∀ i : {i // x (v i) ≠ 0}, 0 < x (v i.val) →
      y.val ∈ P i.val (l i.val)) ↔ y ∈ L.chart 0)
    (h₁ : ∀ y : ↥(⨅ i : {i // x (v i) = 0}, P i.val (l i.val)),
      (∀ i : {i // x (v i) ≠ 0}, x (v i.val) < 0 →
      y.val ∈ P i.val (l i.val)) ↔ y ∈ L.chart 1)

attribute [local instance] Submodule.extendedGroup

include ha he hex hu hf h₀ h₁

/-- At every field-valued point, the moving equations inside the fixed
intersection have finite defects and index equal to the fibre degree
after twisting by one. This does not require stability, a surjective
full diagonal or distinct labels on the vertical rows. -/
theorem finite_and_index_vertical_eq_fiberDegree [Finite ι]
    (hinj : Set.InjOn v {i | x (v i) ≠ 0}) (K : Type u) [Field K] [Algebra R K] :
    letI : AddCommGroup (K ⊗[R] ↥fixedRows) := TensorProduct.addCommGroup
    let Q (i : J) := ((movingRows) i).baseChange K
    let D := LinearMap.pi fun i ↦ (Q i).mkQ
    Module.Finite K (LinearMap.ker D) ∧
    Module.Finite K ((∀ i, (K ⊗[R] ↥fixedRows) ⧸ Q i) ⧸ LinearMap.range D) ∧
    D.index = fiberDegree (𝒪₁ ⊙ₗ L.bundle) (PrimeSpectrum.comap (algebraMap R K) ⊥) := by
  obtain ⟨su, sv⟩ := surjective_pi_mkQ_of_opposite_denominators (H := fixedRows) (P := P)
    (x := x) (a := a) hinj
    (fun i _ ↦ ⟨he i, ha i, hex i, hu i, hf i⟩) (fun m hm ↦ by
      have hzero (i : I) : m (v i.val) = 0 := by
        rcases hm with rfl | rfl
        · exact i.property
        rw [LinearMap.neg_apply, i.property, neg_zero]
      exact HasPolynomialDenominators.iInf
        (fun i ↦ (he i).hasPolynomialDenominators (hzero i) (ha i) (hex i) (hu i) (hf i) _)
        (fun i ↦ (he i).le_comap_of_apply_eq_zero (hzero i) _)) (fun i ↦ l i.val)
  refine PolynomialLattices.finite_and_index_pi_mkQ_baseChange_eq_fiberDegree K L movingRows pos
    h₀ ?_ su sv
  intro y
  refine Iff.trans (forall_congr' fun i ↦ ?_) (h₁ y)
  rw [not_lt, le_iff_lt_or_eq, or_iff_left i.property]
  rfl

variable [Fintype ι] (hv : Injective v)
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ z : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) z = d i)
    {c : ι → ℤ} {t : ℕ} (hc : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ)) (hi : 0 < e)
    (hs : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type*) (_ : Field K) (_ : Algebra R K),
      m • (⊤ : Submodule R K) ≠ ⊤ ∧
      IsIndexStable (fun z ↦ baseChangeAction a K z) (fun i ↦ (P i 0).baseChange K))
    {z : N} (hz : x z = 0) {r s : ℤ} (hle : r + s ≤ 1)
    (hb : ∀ i, x (v i) = 0 → (v i = z ∧ l i ≤ r) ∨ (v i = -z ∧ l i ≤ s))

include hv hp hd hc hr hi hs hz hle hb in
/-- In a stable positive-index family the vertical conditions can be
eliminated without changing the index. The resulting fibre degree
includes every signed bound, including those on the fixed rows. -/
theorem fiberDegree_twist_one_of_geometrically_stable (p : PrimeSpectrum R) :
    fiberDegree (𝒪₁ ⊙ₗ L.bundle) p = e - ∑ i, l i * (d i : ℤ) := by
  let K := p.asIdeal.ResidueField
  have h := (finite_and_index_vertical_eq_fiberDegree ha he hex hu hf l L h₀ h₁ hv.injOn K).2.2
  have hpoint : PrimeSpectrum.comap (algebraMap R K) ⊥ = p :=
    (PrimeSpectrum.residueField_comap p).le ⟨⊥, rfl⟩
  rw [hpoint] at h
  exact h.symm.trans (finite_and_index_comap_fixed_of_geometrically_stable hv ha he hex hu hf hp
    hd hc hr hi hs hle hb hz (fun _ h ↦ h) K).2.2

end QPainleve.IntegralTorus
