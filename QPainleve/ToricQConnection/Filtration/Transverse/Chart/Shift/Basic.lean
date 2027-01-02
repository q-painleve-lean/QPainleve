/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Basic
public import QPainleve.Algebra.QuantumTorus.Projection.Action
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Rescale
public import QPainleve.RingTheory.PowerSeries.Rescale.Completion

/-!
# Translating completed rows on the two charts

The complementary character transfers the row at index `n` to the row
at `n + y(v)`. In the local parameter this is semilinear for rescaling
by `q` at zero and by its inverse at infinity. Neither the global
diagonal condition nor finiteness of any graded piece is needed.
-/

public noncomputable section

open scoped PowerSeries Polynomial
open Module Submodule LaurentPolynomial TauCeti AdicCompletion
open TauCeti.AlgebraicGeometry.projectiveLine

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion

namespace QPainleve.IntegralTorus

section

variable {ι : Type*} {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x y : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (j : Fin 2)
    (ha : ∀ i, 0 < (if j = 0 then 1 else -1) * x (v i) → Antitone (P i))
    (hy : y (o.transverse h x) = 1) (i : {i // 0 < (if j = 0 then 1 else -1) * x (v i)}) (n : ℤ)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "p" => ite (j = 0) q q⁻¹
local notation "d" => y (v i)
local notation "rows" => positiveStep (b := fun k ↦ ε * x (v k)) ha
  (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i
local notation "F" => chartPolynomialRescaleMap q j (AlgHom.projectionShift a hy)
local notation "σ" => AlgHom.toRingHom
  (Polynomial.aeval (R := R) (Polynomial.C (Units.val p) * Polynomial.X))

/-- The shift is a bijection on each polynomial row with the translated bound. -/
theorem bijOn_projectionShift_row :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Set.BijOn F (rows n) (rows (n + d)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have hf : Function.Bijective F := by
    simpa only [Function.Bijective, Function.Injective, Function.Surjective,
      chartPolynomialRescaleMap_apply] using a.bijective_projectionShift hy
  have hp : (rows n : Set M) = F ⁻¹' (rows (n + d) : Set M) := by
    ext z
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_positiveStep, mem_positiveStep,
      chartPolynomialRescaleMap_apply, AlgHom.projectionShift_apply]
    exact ((he i).smul_mem_iff y n z).symm
  rw [hp]
  exact hf.bijOn_preimage

/-- The restriction of the shift to one polynomial row. -/
def rowShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ↥(rows n) →ₛₗ[σ] ↥(rows (n + d)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact (F).restrict fun _ hz ↦ (bijOn_projectionShift_row he j ha hy i n).mapsTo hz

theorem bijective_rowShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Function.Bijective (rowShift he j ha hy i n) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  rw [rowShift, LinearMap.bijective_restrict_iff]
  exact bijOn_projectionShift_row he j ha hy i n

@[simp↓] theorem rowShift_apply :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : rows n, (rowShift he j ha hy i n z).val = (a.projectionShift hy) z.val := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro z
  rw [rowShift, LinearMap.coe_restrict_apply, chartPolynomialRescaleMap_apply]

end

section

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x y : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (j : Fin 2)
    (ha : ∀ i, 0 < (if j = 0 then 1 else -1) * x (v i) → Antitone (P i))
    (hy : y (o.transverse h x) = 1) (i : {i // 0 < (if j = 0 then 1 else -1) * x (v i)}) (n : ℤ)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "p" => ite (j = 0) q q⁻¹
local notation "d" => y (v i)
local notation "I" => Ideal.span (singleton (Polynomial.X : R[X]) : Set R[X])
local notation "rows" => positiveStep (b := fun k ↦ ε * x (v k)) ha
  (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i
local notation "s(" m ")" => rowShift he j ha hy i m
local notation "A(" m ")" => AdicCompletion I (rows m)
local notation "S(" m ")" => Polynomial.rescaleCompletion s(m)

/-- At every integral cut the complementary shift gives a bijection of
completed models over rescaling in the local parameter. -/
theorem bijective_rescaleCompletion_rowShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    Function.Bijective S(n) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact Polynomial.bijective_rescaleCompletion _ (p).isUnit (bijective_rowShift he j ha hy i n)

local notation "ht" => antitone_positiveStep (b := fun k ↦ ε * x (v k)) ha
  (fun k _ ↦ chart_X_smul_mem_iff x j (he k)) i
local notation "incl(" h ")" => AdicCompletion.map I (Submodule.inclusion (ht h))

/-- The bijections commute with inclusions at arbitrary nested cuts. -/
theorem rescaleCompletion_rowShift_map_inclusion {l : ℤ} (hl : n ≤ l) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : A(l), S(n) (incl(hl) z) = incl(add_le_add_left hl d) (S(l) z) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact Polynomial.rescaleCompletion_map s(l) s(n) _ _ (fun z ↦ by
    apply Subtype.ext
    rw [rowShift_apply, Submodule.coe_inclusion, Submodule.coe_inclusion, rowShift_apply])

/-- The completed shift detects every nested integral bound, including
bounds between consecutive parameter powers. -/
theorem rescaleCompletion_rowShift_mem_range_iff {l : ℤ} (hl : n ≤ l) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : A(n), S(n) z ∈ LinearMap.range incl(add_le_add_left hl d) ↔
      z ∈ LinearMap.range incl(hl) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have hf := bijective_rescaleCompletion_rowShift he j ha hy i n
  have hg := bijective_rescaleCompletion_rowShift he j ha hy i l
  have hr : S(n) '' Set.range incl(hl) = Set.range incl(add_le_add_left hl d) := by
    rw [← Set.range_comp, show S(n) ∘ incl(hl) = incl(add_le_add_left hl d) ∘ S(l) from
      funext (rescaleCompletion_rowShift_map_inclusion he j ha hy i n hl), hg.2.range_comp]
  intro z
  change S(n) z ∈ Set.range incl(add_le_add_left hl d) ↔ z ∈ Set.range incl(hl)
  rw [← hr, hf.1.mem_set_image]

end

end QPainleve.IntegralTorus
