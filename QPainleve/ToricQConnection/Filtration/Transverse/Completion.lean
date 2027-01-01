/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Chart
public import QPainleve.Algebra.Module.Filtration.Polynomial.Jet.Completion
import QPainleve.LinearAlgebra.Pi.Subtype

/-!
# Completed charts of the transverse bundle

At either end each ray contributes one finite projective power series
module. Restriction to those rows determines the splitting on polynomial
sections and therefore on the entire formal chart.
-/

public noncomputable section

open scoped PowerSeries Polynomial TensorProduct
open Module Submodule LaurentPolynomial TauCeti AdicCompletion
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (hx : IsPrimitive x) (j : Fin 2)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "z" => (Polynomial.X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])
local notation "J" => {i : ι // 0 < ε * x (v i)}

variable [Finite ι] {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "rows" => positiveStep (b := fun i ↦ ε * x (v i)) (fun i _ ↦ ha i)
  (fun i _ ↦ chart_X_smul_mem_iff x j (he i))

local notation "row(" i ")" => rows i (c i)
local notation "cut" => transverseLattices_chart_eq_iInf he hx j ha hex hD hq hu hf hp hb c
local notation "toRow(" i ")" => Submodule.inclusion
  (le_trans (Eq.le cut) (iInf_le (fun l : J ↦ row(l)) i))

omit [Free ℤ N] [Finite ι] [Module.Finite R (intersectionStep P d)]
    [Projective R (intersectionStep P d)] in
include hD in
private theorem surjective_diagonal_chart :
    Function.Surjective (filtrationDiagonal (fun i : J ↦ P i) (fun i ↦ d i)) := by
  rw [filtrationDiagonal_def] at hD ⊢
  exact ((LinearMap.surjective_pi_iff_subtype _ (fun i ↦ 0 < ε * x (v i))).mp hD).1

/-- On either chart, the diagonal into the completed rows is extension
of scalars to the formal disc. -/
theorem isBaseChange_transverseChart :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := fun i : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(i)
    letI := fun i : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(i)
    IsBaseChange R⟦X⟧ (LinearMap.pi fun i : J ↦ (of I ↥row(i)).comp toRow(i)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have := (L).finite j
  have := (L).projective j
  exact isBaseChange_positiveStepCompletion _ _ (bijective_chartPolynomialModule_X_smul R M j)
    (surjective_diagonal_chart (v := v) (x := x) j hD) _ _ cut

include hx hex hD hq hu hf hp hb in
/-- Each row at the chosen end gives a finite projective module over
power series. The other end uses the inverse Laurent coordinate. -/
theorem finite_projective_transverseRow (i : J) (n : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := Polynomial.powerSeriesModuleAdicCompletion R ↥(rows i n)
    Module.Finite R⟦X⟧ (AdicCompletion I ↥(rows i n)) ∧
      Projective R⟦X⟧ (AdicCompletion I ↥(rows i n)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let c : ι → ℤ := fun _ ↦ n
  let Lₙ := transverseLattices ha hex hD hq he hu hf hp hx hb c
  have := Lₙ.finite j
  have := Lₙ.projective j
  exact finite_projective_positiveStepCompletion _ _ (bijective_chartPolynomialModule_X_smul R M j)
    (surjective_diagonal_chart (v := v) (x := x) j hD) _ _
    (transverseLattices_chart_eq_iInf he hx j ha hex hD hq hu hf hp hb c) i

local notation "splitChart" => isBaseChange_transverseChart he hx j ha hex hD hq hu hf hp hb c

/-- Recover every included ray condition by testing just its completed
factor on the formal expansion of a polynomial section. -/
@[simp↓] theorem transverseChart_equiv_tmul_mem_range_iff (i : J) {l : ℤ} :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(k)
    letI := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(k)
    ∀ (hl : rows i l ≤ row(i)) (s : (L).chart j), (splitChart).equiv (1 ⊗ₜ[R[X]] s) i ∈
      LinearMap.range (AdicCompletion.map I (Submodule.inclusion hl)) ↔ s.val ∈ P i l := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(k)
  have := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(k)
  intro hl s
  rw [IsBaseChange.equiv_tmul, one_smul, LinearMap.pi_apply, LinearMap.comp_apply,
    of_mem_range_map_inclusion_positiveStep_iff _ _ i hl]
  rfl

end QPainleve.IntegralTorus
