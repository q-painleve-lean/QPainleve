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
    (he : ∀ k, IsRayEquivariant a (v k) (P k))
    (ha : ∀ k, 0 < (if j = 0 then (1 : ℤ) else -1) * x (v k) → Antitone (P k))
    (hex : ⨆ n, P i n = ⊤) (n : ℤ)

local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "row" => positiveStep (b := fun k ↦ ε * x (v k))
  ha (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i

/-- Expansion of torus sections into the punctured completion of a single
transverse ray at reference cut `n`. -/
def transverseRayExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    M →ₗ[R[X]] R⸨X⸩ ⊗[R⟦X⟧] AdicCompletion I (row n) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact positiveStepLaurentExpansion (b := fun k ↦ ε * x (v k))
    ha (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n

local notation "ray" => transverseRayExpansion (x := x) j i he ha hex n

theorem transverseRayExpansion_def :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ray = positiveStepLaurentExpansion (b := fun k ↦ ε * x (v k))
      ha (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n := by rfl

/-- On the reference step, transverse ray expansion sends each element to
its formal completion. -/
@[simp] theorem transverseRayExpansion_apply_coe :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ y : row n, ray y.val = 1 ⊗ₜ[R⟦X⟧] of I _ y := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro y
  rw [transverseRayExpansion_def, positiveStepLaurentExpansion_apply_coe]

/-- Pulling back the power series span of any cut along transverse ray
expansion recovers that cut exactly. -/
@[simp↓] theorem transverseRayExpansion_mem_span_image_iff (l : ℤ) (y : M) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ray y ∈ span R⟦X⟧ (ray '' (P i l : Set M)) ↔ y ∈ P i l := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  rw [transverseRayExpansion_def]
  exact positiveStepLaurentExpansion_mem_span_image_iff ha
    (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n l y

/-- Changing the reference cut carries the expansion at one cut to the
expansion at the other. -/
@[simp↓] theorem positiveStepExpansionEquiv_transverseRayExpansion (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ y : M, positiveStepExpansionEquiv (b := fun k ↦ ε * x (v k)) ha
      (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i n l (ray y) =
      transverseRayExpansion (x := x) j i he ha hex l y := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro y
  rw [transverseRayExpansion_def, transverseRayExpansion_def,
    positiveStepExpansionEquiv_positiveStepLaurentExpansion]

variable (hu : IsPrimitive (v i))
    [Module.Finite R ((P i 0).Subquotient (P i 1))]

include hu in
/-- Each transverse expansion spans its full Laurent module, without a
diagonal hypothesis on the other rays or projectivity of the first grade. -/
theorem span_range_transverseRayExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    span R⸨X⸩ (Set.range ray) = ⊤ := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have := finite_transverseRow (x := x) he j ha i n hu
  rw [transverseRayExpansion_def]
  exact span_range_positiveStepLaurentExpansion_eq_top ha
    (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n n

variable [Projective R ((P i 0).Subquotient (P i 1))]

/-- The projective lattice at a cut of a single ray in the family's ambient
punctured module. Only this ray needs exhaustivity, primitivity and finite
projective grades. -/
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
  have ht := fun l ↦ finite_projective_transverseRow (x := x) he j ha i l hu
  have := fun l ↦ (ht l).1
  have := fun l ↦ (ht l).2
  exact positiveStepLaurentLattice (b := fun k ↦ ε * x (v k))
    ha (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n l

local notation "Λ" => transverseRayLattice (x := x) j i he ha hex n hu

@[simp] theorem toSubmodule_transverseRayLattice (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    (Λ l).toSubmodule = span R⟦X⟧ (ray '' (P i l : Set M)) := by
  simp only [transverseRayLattice, transverseRayExpansion_def,
    toSubmodule_positiveStepLaurentLattice]

/-- The underlying power series submodule of the transverse ray lattice
is the transported punctured completion of that cut. -/
theorem toSubmodule_transverseRayLattice_eq_positiveStepPuncturedSubmodule (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    (Λ l).toSubmodule = positiveStepPuncturedSubmodule ha
      (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i n l := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have ht := finite_projective_transverseRow (x := x) he j ha i l hu
  have := ht.1
  have := ht.2
  exact toSubmodule_positiveStepLaurentLattice_eq_positiveStepPuncturedSubmodule ha
    (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n l

@[simp↓] theorem mem_transverseRayLattice_iff (l : ℤ) (y : M) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ray y ∈ Λ l ↔ y ∈ P i l := by
  simp only [transverseRayLattice, transverseRayExpansion_def,
    positiveStepLaurentExpansion_mem_lattice_iff]

theorem antitone_transverseRayLattice : Antitone Λ := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have ht := fun l ↦ finite_projective_transverseRow (x := x) he j ha i l hu
  have := fun l ↦ (ht l).1
  have := fun l ↦ (ht l).2
  exact antitone_positiveStepLaurentLattice (b := fun k ↦ ε * x (v k))
    ha (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) hz i hex n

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
