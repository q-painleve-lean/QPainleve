/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Completion
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Shift
public import QPainleve.ToricQConnection.Filtration.Transverse.Shift.Lattices
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Splitting the completed transverse shift into ray shifts

On the entire formal chart the complementary shift becomes the
product of the semilinear maps between the individual completed rows.
-/

public noncomputable section

open scoped PowerSeries Polynomial TensorProduct
open Module Submodule LaurentPolynomial TauCeti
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

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "p" => ite (j = 0) q q⁻¹
local notation "σ" => AlgHom.toRingHom
  (Polynomial.aeval (R := R) (Polynomial.C (Units.val p) * Polynomial.X))
local notation "L(" e ")" => transverseLattices ha hex hD hq he hu hf hp hx hb e
local notation "c'" => fun i ↦ c i + y (v i)
local notation "F" => chartPolynomialRescaleMap q j (AlgHom.projectionShift a hy)

private theorem bijOn_transverseChart :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Set.BijOn F (L(c).chart j) (L(c').chart j) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have hf' : Function.Injective F := by
    simpa only [Function.Injective, chartPolynomialRescaleMap_apply] using
      (a.bijective_projectionShift hy).injective
  have he' : F '' (L(c).chart j : Set M) = (L(c').chart j : Set M) := by
    rw [show ⇑F = ⇑(a.projectionShift hy) from funext (chartPolynomialRescaleMap_apply q j _)]
    exact image_projectionShift_transverseLattices_chart ha hex hD hq he hu hf hp hx hb c hy j
  rw [← he']
  exact hf'.injOn.bijOn_image

local notation "hF" => bijOn_transverseChart he hx j ha hex hD hq hu hf hp hb c hy

/-- The complementary character on polynomial sections of the two cuts. -/
def transverseChartShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ↥(L(c).chart j) →ₛₗ[σ] ↥(L(c').chart j) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact (F).restrict fun _ hz ↦ (hF).mapsTo hz

local notation "s" => transverseChartShift he hx j ha hex hD hq hu hf hp hb c hy

@[simp↓] theorem transverseChartShift_apply :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : L(c).chart j, (s z).val = (a.projectionShift hy) z.val := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro z
  rw [transverseChartShift, LinearMap.coe_restrict_apply, chartPolynomialRescaleMap_apply]

theorem bijective_transverseChartShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Function.Bijective s := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  rw [transverseChartShift, LinearMap.bijective_restrict_iff]
  exact hF

local notation "rows" => positiveStep (b := fun i ↦ ε * x (v i)) (fun i _ ↦ ha i)
  (fun i _ ↦ chart_X_smul_mem_iff x j (he i))
local notation "row(" i ")" => rows i (c i)
local notation "shifted(" i ")" => rows i (c i + y (v i))
local notation "splitAt(" e ")" => isBaseChange_transverseChart he hx j ha hex hD hq hu hf hp hb e
local notation "S" => LinearMap.baseChangeₛₗ (τ := PowerSeries.rescale (Units.val p))
  s (PowerSeries.rescale_algebraMap_polynomial (Units.val p))
local notation "T(" i ")" => Polynomial.rescaleCompletion
  (rowShift he j (fun k _ ↦ ha k) hy i (c i))

/-- The formal shift in the splitting by rays. This identity holds on
all formal vectors, including those outside the image of the chart sections. -/
theorem transverseChart_equiv_baseChange_shift (i : J) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(k)
    letI := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(k)
    letI := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥shifted(k)
    letI := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥shifted(k)
    ∀ z : R⟦X⟧ ⊗[R[X]] ↥(L(c).chart j),
      (splitAt(c')).equiv (S z) i = T(i) ((splitAt(c)).equiv z i) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(k)
  have := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(k)
  let := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥shifted(k)
  have := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥shifted(k)
  intro z
  induction z with
  | tmul r u =>
    rw [LinearMap.baseChangeₛₗ_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul,
      Pi.smul_apply, Pi.smul_apply, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, map_smulₛₗ, Polynomial.rescaleCompletion_of]
    congr 2
    apply Subtype.ext
    rw [Submodule.coe_inclusion, rowShift_apply, Submodule.coe_inclusion,
      transverseChartShift_apply]
  | add z w hz hw =>
    rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hz, hw]

/-- The bijections on all the completed rows give a bijection on
the formal chart, even when there are no rays at this end. -/
theorem bijective_baseChange_transverseChartShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Function.Bijective S := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥row(k)
  have := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥row(k)
  let := fun k : J ↦ Polynomial.powerSeriesModuleAdicCompletion R ↥shifted(k)
  have := fun k : J ↦ Polynomial.isScalarTower_powerSeriesModuleAdicCompletion R ↥shifted(k)
  apply ((splitAt(c')).equiv.bijective.of_comp_iff' _).mp
  have H : ⇑(splitAt(c')).equiv ∘ S =
      Pi.map (fun k : J ↦ ⇑T(k)) ∘ (splitAt(c)).equiv :=
    funext fun z ↦ funext fun k ↦
      transverseChart_equiv_baseChange_shift he hx j ha hex hD hq hu hf hp hb c hy k z
  rw [H]
  exact (Function.Bijective.piMap fun k : J ↦
    bijective_rescaleCompletion_rowShift he j (fun l _ ↦ ha l) hy k (c k)).comp
      (splitAt(c)).equiv.bijective

end QPainleve.IntegralTorus
