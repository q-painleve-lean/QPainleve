/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.Shift
public import QPainleve.Algebra.QuantumTorus.Laurent.Expansion
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Shift.Basic
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Expansion
public import QPainleve.RingTheory.LaurentSeries.ScalarTower
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Module.Equiv.RestrictScalars.OfAlgEquiv

/-!
# The complementary shift on the punctured row of a transverse ray

The same construction works for the two choices of chart. The global
variable acts through the signed power of the local parameter.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial LaurentPolynomial
open Module Submodule LaurentPolynomial TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry.projectiveLine

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.IntegralTorus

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
local notation "hs" => fun k _ ↦ chart_X_smul_mem_iff x j (he k)
local notation "row" => positiveStep (b := fun k ↦ ε * x (v k)) ha hs i
local notation "V" => puncturedCompletion R (row n)
local notation "F" => chartPolynomialRescaleMap q j (AlgHom.projectionShift a hy)
local notation "hF(" l ")" => bijOn_projectionShift_row he j ha hy i l
local notation "S" => positiveStepLaurentShift ha hs i (a := d) (q := p)
  F n (Set.BijOn.mapsTo hF(n))

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The complementary character on the punctured row, expressed as an
automorphism over the coefficient ring. -/
def transverseRayShift :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    V ≃ₗ[R] V := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  exact LinearEquiv.restrictScalarsOfAlgEquiv
    (φ := AlgEquiv.ofCommutes (TauCeti.LaurentSeries.rescale p).toRingEquiv fun r ↦ by
      rw [TauCeti.LaurentSeries.algebraMap_eq_C]
      exact TauCeti.LaurentSeries.rescale_C p r)
    (LinearEquiv.ofBijective S (bijective_positiveStepLaurentShift ha hs i F n hF(n)))


local notation "G" => transverseRayShift he j ha hy i n

theorem transverseRayShift_apply :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : V, G z = S z := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro z
  rw [transverseRayShift, LinearEquiv.coe_restrictScalarsOfAlgEquiv, LinearEquiv.ofBijective_apply]

/-- The scalar rescaling is by the inverse unit on the negative chart. -/
theorem transverseRayShift_smul :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ c : R⸨X⸩, ∀ z : V, G (c • z) = TauCeti.LaurentSeries.rescale p c • G z := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro c z
  rw [transverseRayShift_apply, transverseRayShift_apply, map_smulₛₗ]
  rfl

variable (hex : ⨆ k, P i k = ⊤)
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "ray" => positiveStepLaurentExpansion ha hs hz i hex n

/-- On expansion of torus sections, the two operators are the signed
coordinate and the completed complementary shift. -/
theorem transverseRayExpansion_mem_intertwiners :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
    (ray).restrictScalars R ∈
      (Operators.ofLaurentShift (a.bijective_projectionShift hy)).intertwiners
        (Operators.ofRescale (transverseRayShift_smul he j ha hy i n)
          (s := ε) (by split <;> simp)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
  erw [Operators.mem_intertwiners_ofLaurentShift_ofRescale_iff]
  constructor
  · intro w
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      transverseRayShift_apply, positiveStepLaurentShift_positiveStepLaurentExpansion,
      chartPolynomialRescaleMap_apply]
    rfl
  apply map_smul_eq_laurentEval_smul
  have hX (w : M) : ray ((genericUnit R) ^ ε • w) = (unitX : R⸨X⸩ˣ) • ray w := by
    rw [Units.smul_def, genericUnit_zpow_val, ← chartPolynomialModule_X_smul R M j,
      LinearMap.map_X_smul_eq_unitX_smul]
  intro w
  have he' := TauCeti.apply_zpow_smul hX ε w
  rw [← zpow_mul, show ε * ε = 1 by split <;> decide, zpow_one, Units.smul_def,
    genericUnit_val] at he'
  exact he'

section

variable (ha' : ∀ i, Antitone (P i)) (hu : IsPrimitive (v i))
    [Module.Finite R ((P i 0).Subquotient (P i 1))]
    [Projective R ((P i 0).Subquotient (P i 1))]

local notation "Λ" => transverseRayLattice (x := x) j i he ha' hex n hu
local notation "ha₀" => fun k _ ↦ ha' k
local notation "E" => positiveStepLaurentExpansion (b := fun k ↦ ε * x (v k)) ha₀ hs hz i hex n

include hu in
/-- Each transverse expansion spans its full Laurent module, without a
diagonal hypothesis on the other rays. -/
theorem span_range_transverseRayExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    span R⸨X⸩ (Set.range E) = ⊤ := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := Polynomial.powerSeriesModuleAdicCompletion R ↥(positiveStep ha₀ hs i n)
  have := (finite_projective_transverseRow (x := x) he j ha' i n hu).1
  exact span_range_positiveStepLaurentExpansion_eq_top ha₀ hs hz i hex n n

/-- The shift transfers every projective row lattice by the degree of the
complementary character. The reference cut and the lattice cut are independent. -/
theorem image_transverseRayShift (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    transverseRayShift he j ha₀ hy i n '' ((Λ l).toSubmodule : Set _) =
      ((Λ (l + d)).toSubmodule : Set _) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have hsp := span_range_transverseRayExpansion he j i n hex ha' hu
  have hl (k : ℤ) : (Λ k).toSubmodule = positiveStepPuncturedSubmodule ha₀ hs i n k := by
    rw [toSubmodule_transverseRayLattice]
    exact ((positiveStepPuncturedSubmodule_eq_span_iff ha₀ hs hz i hex n k).mpr hsp).symm
  rw [show ⇑(transverseRayShift he j ha₀ hy i n) = _ from
    funext (transverseRayShift_apply he j ha₀ hy i n), hl, hl]
  exact image_positiveStepLaurentShift ha₀ hs i (a := d) (q := p)
    F n (bijOn_projectionShift_row he j ha₀ hy i n).mapsTo l
    (bijOn_projectionShift_row he j ha₀ hy i l)

end

end QPainleve.IntegralTorus
