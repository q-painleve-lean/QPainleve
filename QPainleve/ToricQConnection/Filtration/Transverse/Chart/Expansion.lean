/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Laurent
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Completion

/-!
# Transverse ray expansions on the punctured formal discs

On each end the coordinate is taken in the direction of that chart.
Every cut of an individual row is recovered on all torus sections by
pullback of a projective lattice. Simultaneous expansion identifies the
punctured module and carries the chart to the product of the cut lattices
after taking the power series span.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Polynomial TensorProduct Pointwise
open Module Submodule LaurentPolynomial TauCeti AdicCompletion
open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x : Dual ℤ N}

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "z" => (Polynomial.X : R[X])
local notation "I" => Ideal.span (singleton z : Set R[X])

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

section Single

variable (j : Fin 2) (i : {i : ι // 0 < (if j = 0 then (1 : ℤ) else -1) * x (v i)})
    (he : IsRayEquivariant a (v i) (P i)) (ha : Antitone (P i))
    (hex : ⨆ n, P i n = ⊤) (n : ℤ) (hu : IsPrimitive (v i))
    [Module.Finite R ((P i 0).Subquotient (P i 1))]
    [Projective R ((P i 0).Subquotient (P i 1))]

local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "weight" => fun _ : Unit ↦ ε * x (v i)
local notation "idx" => (Subtype.mk () i.property : {k // 0 < (weight) k})
local notation "row" => positiveStep (b := weight) (F := fun _ ↦ P i)
  (fun _ _ ↦ ha) (fun _ _ ↦ chart_X_smul_mem_iff x j he) idx
local notation "ray" => positiveStepLaurentExpansion (b := weight) (F := fun _ ↦ P i)
  (fun _ _ ↦ ha) (fun _ _ ↦ chart_X_smul_mem_iff x j he) hz idx hex n

/-- The projective lattice at a cut of a single ray. Only this ray
needs equivariance, antitonicity, exhaustivity and finite projective grades. -/
def transverseRayLattice (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ProjectiveLattice R⟦X⟧ R⸨X⸩ (R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion I (row n)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have ht := fun l ↦ finite_projective_transverseRow (x := x)
    (v := fun _ : Unit ↦ v i) (P := fun _ ↦ P i) (fun _ ↦ he) j (fun _ ↦ ha) idx l hu
  have := fun l ↦ (ht l).1
  have := fun l ↦ (ht l).2
  exact positiveStepLaurentLattice (b := weight) (F := fun _ ↦ P i)
    (fun _ _ ↦ ha) (fun _ _ ↦ chart_X_smul_mem_iff x j he) hz idx hex n l

local notation "Λ" => transverseRayLattice (x := x) j i he ha hex n hu

@[simp] theorem toSubmodule_transverseRayLattice (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    (Λ l).toSubmodule = span R⟦X⟧ (ray '' (P i l : Set M)) := by
  simp only [transverseRayLattice, toSubmodule_positiveStepLaurentLattice]

@[simp↓] theorem mem_transverseRayLattice_iff (l : ℤ) (y : M) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ray y ∈ Λ l ↔ y ∈ P i l := by
  simp only [transverseRayLattice, positiveStepLaurentExpansion_mem_lattice_iff]

theorem antitone_transverseRayLattice : Antitone Λ := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have ht := fun l ↦ finite_projective_transverseRow (x := x)
    (v := fun _ : Unit ↦ v i) (P := fun _ ↦ P i) (fun _ ↦ he) j (fun _ ↦ ha) idx l hu
  have := fun l ↦ (ht l).1
  have := fun l ↦ (ht l).2
  exact antitone_positiveStepLaurentLattice (b := weight) (F := fun _ ↦ P i)
    (fun _ _ ↦ ha) (fun _ _ ↦ chart_X_smul_mem_iff x j he) hz idx hex n

/-- Integral powers of the chart coordinate translate the lattice by
the signed weight at this end. -/
theorem map_smulOfUnit_transverseRayLattice (l k : ℤ) :
    (Λ l).map (LinearEquiv.smulOfUnit ((TauCeti.LaurentSeries.unitX : R⸨X⸩ˣ) ^ k)) =
      Λ (l + k • (ε * x (v i))) := by
  simp only [transverseRayLattice, map_smulOfUnit_positiveStepLaurentLattice]

end Single

variable (he : ∀ i, IsRayEquivariant a (v i) (P i)) (hx : IsPrimitive x) (j : Fin 2)
    (ha : ∀ i, Antitone (P i)) [Finite ι] {d : ι → ℤ}
    (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "J" => {i : ι // 0 < ε * x (v i)}
local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "cut" => transverseLattices_chart_eq_iInf he hx j ha hex hD hq hu hf hp hb c
local notation "E(" i "," n ")" => positiveStepLaurentExpansion (b := fun k ↦ ε * x (v k))
  (fun k _ ↦ ha k) (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i (hex i) n
local notation "expand" => LinearMap.pi (fun i : J ↦ E(i, c i))
local notation "splitChart" => isBaseChange_transverseChart he hx j ha hex hD hq hu hf hp hb c

include hx hD hq hu hf hp hb in
/-- After extension to Laurent series, simultaneous expansion identifies
all torus sections with the product of the punctured ray modules. -/
theorem isBaseChange_transverseExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    IsBaseChange R⸨X⸩ expand := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact isBaseChange_pi_positiveStepLaurentExpansion _ _ hz (fun i ↦ hex i) _ cut splitChart

/-- The power series span of the expanded chart is exactly the product
of the individual spans. -/
theorem span_image_transverseExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    span R⟦X⟧ (expand '' ((L).chart j : Set M)) =
      Submodule.pi Set.univ (fun i : J ↦ span R⟦X⟧ (E(i, c i) '' (P i (c i) : Set M))) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact span_image_pi_positiveStepLaurentExpansion _ _ hz (fun i ↦ hex i) _ (cut).le
    (splitChart).span_range_eq_top

end QPainleve.IntegralTorus
