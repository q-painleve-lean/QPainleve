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

/-- Changing the reference cut intertwines the completed transverse ray shifts. -/
theorem positiveStepExpansionEquiv_transverseRayShift (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ z : V,
      positiveStepExpansionEquiv (b := fun k ↦ ε * x (v k)) ha hs i n l (G z) =
        transverseRayShift he j ha hy i l
          (positiveStepExpansionEquiv (b := fun k ↦ ε * x (v k)) ha hs i n l z) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro z
  rw [transverseRayShift_apply, transverseRayShift_apply]
  exact positiveStepExpansionEquiv_positiveStepLaurentShift ha hs i F n
    (Set.BijOn.mapsTo hF(n)) l (Set.BijOn.mapsTo hF(l)) z

variable (hex : ⨆ k, P i k = ⊤)
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "ray" => transverseRayExpansion (x := x) j i he ha hex n

/-- The completed transverse ray shift extends the projection shift on
expanded torus sections. -/
@[simp↓] theorem transverseRayShift_transverseRayExpansion :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    ∀ w : M, G (ray w) = ray (a.projectionShift hy w) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  intro w
  rw [transverseRayShift_apply, transverseRayExpansion_def,
    positiveStepLaurentShift_positiveStepLaurentExpansion, chartPolynomialRescaleMap_apply]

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
    exact (transverseRayShift_transverseRayExpansion he j ha hy i n hex w).symm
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

variable (hu : IsPrimitive (v i))
    [Module.Finite R ((P i 0).Subquotient (P i 1))]
    [Projective R ((P i 0).Subquotient (P i 1))]

local notation "Λ" => transverseRayLattice (x := x) j i he ha hex n hu

/-- The shift transfers every projective row lattice by the degree of the
complementary character. The reference cut and the lattice cut are independent. -/
theorem image_transverseRayShift (l : ℤ) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    G '' ((Λ l).toSubmodule : Set _) = ((Λ (l + d)).toSubmodule : Set _) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  have hsp := span_range_transverseRayExpansion j i he ha hex n hu
  rw [transverseRayExpansion_def] at hsp
  have hl (k : ℤ) : (Λ k).toSubmodule = positiveStepPuncturedSubmodule ha hs i n k := by
    rw [toSubmodule_transverseRayLattice, transverseRayExpansion_def]
    exact ((positiveStepPuncturedSubmodule_eq_span_iff ha hs hz i hex n k).mpr hsp).symm
  rw [show ⇑(G) = _ from funext (transverseRayShift_apply he j ha hy i n), hl, hl]
  exact image_positiveStepLaurentShift ha hs i (a := d) (q := p)
    F n (bijOn_projectionShift_row he j ha hy i n).mapsTo l
    (bijOn_projectionShift_row he j ha hy i l)

end

end QPainleve.IntegralTorus
