/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Examples
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Internal.LogCalabiYau
public import QPainleve.SignedClusterModularGroup.Realization.Presentation.Anticanonical

/-!
# Concrete nef square-zero log Calabi–Yau cycle pairs (`A₂⁽¹⁾` and `A₃⁽¹⁾`)

Constructs and computes the Layer 8.1 integral-lattice and cluster-modular-group invariants of
standard nef square-zero log Calabi–Yau `CyclePair`s obtained by internal blow-ups of `ℙ²`,
`𝔽_0 = ℙ¹ × ℙ¹`, and `𝔽_2`:

1. **`projectivePlaneNinePoints` (`A₂⁽¹⁾`, Roadmap §8.1 check #4)**: `ℙ²` blown up at `3` smooth
   points on each of its `3` sides (`r = 9`, `n = 3`), with Picard rank `10`, signature `(1, 0, 9)`,
   `D² = 0`, `rank D^⊥ = 7`, even negative-definite reduced orthogonal lattice `R` of rank `6`
   (`-Q(E₆)`), saturation index `s = 1`, and cluster modular group realization on `Fin 9`.
2. **`hirzebruchZeroEightPoints` (`A₃⁽¹⁾`)**: `𝔽_0 = ℙ¹ × ℙ¹` blown up at `2` smooth points on
   each of its `4` sides (`r = 8`, `n = 4`), with Picard rank `10`, signature `(1, 0, 9)`,
   `D² = 0`, `rank D^⊥ = 6`, even negative-definite `R` of rank `5` (`-Q(D₅)`), and cluster
   modular group realization on `Fin 8`.
3. **`hirzebruchOneEightPoints` (`A₃⁽¹⁾`)**: `𝔽_1` blown up at `(2, 3, 2, 1)` smooth points on
   its `4` sides (`r = 8`, `n = 4`), verified to be nef square-zero with signature `(1, 0, 9)`,
   `rank D^⊥ = 6`, and even negative-definite `R` of rank `5`.
4. **`hirzebruchTwoEightPoints` (`A₃⁽¹⁾`)**: `𝔽_2` blown up at `(2, 4, 2, 0)` smooth points on
   its `4` sides (`r = 8`, `n = 4`, no blow-up centers on the `(-2)`-section), verified to be nef
   square-zero with the same lattice invariants.

## Main declarations

* `QPainleve.CyclePair.projectivePlaneNinePoints`,
  `QPainleve.CyclePair.isNefSquareZero_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.not_exists_toric_pairIso_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.signature_picardLattice_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.finrank_reducedBoundaryOrthogonal_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.isNegDef_reducedBoundaryOrthogonal_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.isEven_reducedBoundaryOrthogonal_projectivePlaneNinePoints`,
  `QPainleve.CyclePair.saturationIndex_projectivePlaneNinePoints`, and
  `QPainleve.CyclePair.exists_picardGroupEquivs_projectivePlaneNinePoints`.
* `QPainleve.CyclePair.hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.isNefSquareZero_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.not_exists_toric_pairIso_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.signature_picardLattice_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.finrank_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.isNegDef_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints`,
  `QPainleve.CyclePair.isEven_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints`, and
  `QPainleve.CyclePair.exists_picardGroupEquivs_hirzebruchZeroEightPoints`.
* `QPainleve.CyclePair.hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.isNefSquareZero_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.not_exists_toric_pairIso_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.signature_picardLattice_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.finrank_reducedBoundaryOrthogonal_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.isNegDef_reducedBoundaryOrthogonal_hirzebruchOneEightPoints`,
  `QPainleve.CyclePair.isEven_reducedBoundaryOrthogonal_hirzebruchOneEightPoints`, and
  `QPainleve.CyclePair.exists_picardGroupEquivs_hirzebruchOneEightPoints`.
* `QPainleve.CyclePair.hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.isNefSquareZero_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.not_exists_toric_pairIso_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.signature_picardLattice_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.finrank_boundaryOrthogonal_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.finrank_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.isNegDef_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints`,
  `QPainleve.CyclePair.isEven_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints`, and
  `QPainleve.CyclePair.exists_picardGroupEquivs_hirzebruchTwoEightPoints`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric

universe u

namespace QPainleve.CyclePair

section GeneralField

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The nine-ray assignment blowing up three smooth points on each of the three sides of `ℙ²`
(type `A₂⁽¹⁾`, Roadmap §8.1 check #4). -/
def projectivePlaneNineRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 9 → (Fan.projectiveSpace b hi).Ray :=
  fun t ↦ Fan.projectivePlaneCyclicRays b hi (t.val / 3 : ℕ)

/-- Blowing up three smooth points on each of the three sides of `ℙ²` (nine points total) yields a
nef square-zero log Calabi–Yau `CyclePair` of type `A₂⁽¹⁾`. -/
abbrev projectivePlaneNinePoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 9 → Fˣ) : CyclePair F 3 :=
  ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneNineRays b hi) c

/-- `ℙ²` blown up at three smooth points on each side has Picard rank `10`. -/
theorem finrank_picard_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    Module.finrank ℤ
      (Additive (LineBundleClass (projectivePlaneNinePoints F b hi c).surface)) = 10 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- The eight-ray assignment blowing up two smooth points on each of the four sides of
`𝔽_0 = ℙ¹ × ℙ¹` (type `A₃⁽¹⁾`). -/
def hirzebruchZeroEightRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 8 → (Fan.hirzebruch b 0 hi).Ray :=
  fun t ↦ Fan.hirzebruchCyclicRays b 0 hi (t.val / 2 : ℕ)

/-- Blowing up two smooth points on each of the four sides of `𝔽_0 = ℙ¹ × ℙ¹` (eight points total)
yields a nef square-zero log Calabi–Yau `CyclePair` of type `A₃⁽¹⁾`. -/
abbrev hirzebruchZeroEightPoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) : CyclePair F 4 :=
  ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroEightRays b hi) c

/-- `𝔽_0 = ℙ¹ × ℙ¹` blown up at two smooth points on each side has Picard rank `10`. -/
theorem finrank_picard_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      (Additive (LineBundleClass (hirzebruchZeroEightPoints F b hi c).surface)) = 10 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) _ _

/-- The eight-ray assignment blowing up `(2, 3, 2, 1)` smooth points on the four sides of `𝔽_1`
(type `A₃⁽¹⁾`). -/
def hirzebruchOneEightRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 8 → (Fan.hirzebruch b 1 hi).Ray :=
  fun t ↦ Fan.hirzebruchCyclicRays b 1 hi
    (if t.val < 2 then 0 else if t.val < 5 then 1 else if t.val < 7 then 2 else 3)

/-- Blowing up `(2, 3, 2, 1)` smooth points on the four sides of `𝔽_1` (eight points total) yields
a nef square-zero log Calabi–Yau `CyclePair` of type `A₃⁽¹⁾`. -/
abbrev hirzebruchOneEightPoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) : CyclePair F 4 :=
  ofInternalBlowup F (Fan.isRegular_hirzebruch b 1 hi)
    (Fan.isComplete_hirzebruch b 1 hi) b (Fan.hirzebruchCyclicRays b 1 hi)
    (Fan.hirzebruchCyclicRays_spec b 1 hi) (hirzebruchOneEightRays b hi) c

/-- `𝔽_1` blown up at `(2, 3, 2, 1)` smooth boundary points has Picard rank `10`. -/
theorem finrank_picard_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      (Additive (LineBundleClass (hirzebruchOneEightPoints F b hi c).surface)) = 10 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_hirzebruch b 1 hi)
    (Fan.isComplete_hirzebruch b 1 hi) b (Fan.hirzebruchCyclicRays b 1 hi)
    (Fan.hirzebruchCyclicRays_spec b 1 hi) _ _

/-- The eight-ray assignment blowing up `(2, 4, 2, 0)` smooth points on the four sides of `𝔽_2`
(none on the `(-2)`-section, type `A₃⁽¹⁾`). -/
def hirzebruchTwoEightRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 8 → (Fan.hirzebruch b 2 hi).Ray :=
  fun t ↦ Fan.hirzebruchCyclicRays b 2 hi (if t.val < 2 then 0 else if t.val < 6 then 1 else 2)

/-- Blowing up `(2, 4, 2, 0)` smooth points on the four sides of `𝔽_2` (eight points total) yields
a nef square-zero log Calabi–Yau `CyclePair` of type `A₃⁽¹⁾`. -/
abbrev hirzebruchTwoEightPoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) : CyclePair F 4 :=
  ofInternalBlowup F (Fan.isRegular_hirzebruch b 2 hi)
    (Fan.isComplete_hirzebruch b 2 hi) b (Fan.hirzebruchCyclicRays b 2 hi)
    (Fan.hirzebruchCyclicRays_spec b 2 hi) (hirzebruchTwoEightRays b hi) c

/-- `𝔽_2` blown up at `(2, 4, 2, 0)` smooth boundary points has Picard rank `10`. -/
theorem finrank_picard_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      (Additive (LineBundleClass (hirzebruchTwoEightPoints F b hi c).surface)) = 10 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_hirzebruch b 2 hi)
    (Fan.isComplete_hirzebruch b 2 hi) b (Fan.hirzebruchCyclicRays b 2 hi)
    (Fan.hirzebruchCyclicRays_spec b 2 hi) _ _

end GeneralField

section AlgClosed

variable (F : Type) [Field F] [IsAlgClosed F] {N V : Type}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-! ### `ℙ²` blown up at `3 + 3 + 3` boundary points (`A₂⁽¹⁾`) -/

/-- **Concrete nef square-zero cycle pair (`A₂⁽¹⁾`, Roadmap §8.1 check #4).** Blowing up three
smooth points on each of the three sides of `ℙ²` produces a nef square-zero log Calabi–Yau
`CyclePair` (`D` nef and `D² = 0`). -/
theorem isNefSquareZero_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    (projectivePlaneNinePoints F b hi c).IsNefSquareZero := by
  classical
  rw [isNefSquareZero_ofInternalBlowup_iff]
  intro j
  rw [Fan.projectivePlane_rayBoundarySelfIntersection F b hi j]
  have hcard : (Finset.univ.filter fun t : Fin 9 ↦
      projectivePlaneNineRays b hi t = Fan.projectivePlaneCyclicRays b hi j).card = 3 := by
    have hfilt : (Finset.univ.filter fun t : Fin 9 ↦
        projectivePlaneNineRays b hi t = Fan.projectivePlaneCyclicRays b hi j) =
        Finset.univ.filter fun t : Fin 9 ↦ ((t.val / 3 : ℕ) : ZMod 3) = j := by
      ext t
      simp [projectivePlaneNineRays]
    rw [hfilt]
    fin_cases j <;> decide
  norm_num [hcard]

/-- On `projectivePlaneNinePoints`, `D² = 0`. -/
theorem classIntersectionNumber_boundary_self_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    Chow.classIntersectionNumber F (projectivePlaneNinePoints F b hi c).surface
      (projectivePlaneNinePoints F b hi c).boundaryLineBundleClass
      (projectivePlaneNinePoints F b hi c).boundaryLineBundleClass = 0 :=
  (isNefSquareZero_projectivePlaneNinePoints F b hi c).self_intersection_eq_zero

/-- `projectivePlaneNinePoints` (`A₂⁽¹⁾`) has boundary complexity `9`. -/
theorem hasBoundaryComplexity_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    (projectivePlaneNinePoints F b hi c).boundaryIdeal.HasBoundaryComplexity 9 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- The anticanonical boundary class of `projectivePlaneNinePoints` is primitive. -/
theorem isPrimitive_boundaryLineBundleClass_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (projectivePlaneNinePoints F b hi c).boundaryLineBundleClass) :=
  (projectivePlaneNinePoints F b hi c).isPrimitive_boundaryLineBundleClass_of_isNefSquareZero
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- `projectivePlaneNinePoints` (`A₂⁽¹⁾`) is strictly non-toric (in any characteristic). -/
theorem not_exists_toric_pairIso_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 9 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (projectivePlaneNinePoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `projectivePlaneNinePoints` has signature `(1, 0, 9)`. -/
theorem signature_picardLattice_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    (projectivePlaneNinePoints F b hi c).picardLattice.signature = (1, 0, 9) :=
  (projectivePlaneNinePoints F b hi c).signature_picardLattice_of_isNefSquareZero
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- On `projectivePlaneNinePoints` (`n = 3`), `rank D^⊥ = 7`. -/
theorem finrank_boundaryOrthogonal_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    Module.finrank ℤ (projectivePlaneNinePoints F b hi c).boundaryOrthogonal = 7 :=
  (projectivePlaneNinePoints F b hi c).finrank_boundaryOrthogonal_of_isNefSquareZero
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- On `projectivePlaneNinePoints` (`A₂⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` has
rank `6` (and is even and negative definite, isometric to `-Q(E₆)`). -/
theorem finrank_reducedBoundaryOrthogonal_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    Module.finrank ℤ
      ((projectivePlaneNinePoints F b hi c).reducedBoundaryOrthogonalLattice
        (isNefSquareZero_projectivePlaneNinePoints F b hi c)) = 6 :=
  (projectivePlaneNinePoints F b hi c).finrank_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- On `projectivePlaneNinePoints` (`A₂⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
negative definite. -/
theorem isNegDef_reducedBoundaryOrthogonal_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    ((projectivePlaneNinePoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_projectivePlaneNinePoints F b hi c)).IsNegDef :=
  (projectivePlaneNinePoints F b hi c).isNegDef_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- On `projectivePlaneNinePoints` (`A₂⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
even. -/
theorem isEven_reducedBoundaryOrthogonal_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    ((projectivePlaneNinePoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_projectivePlaneNinePoints F b hi c)).IsEven :=
  (projectivePlaneNinePoints F b hi c).isEven_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-- On `projectivePlaneNinePoints` (`A₂⁽¹⁾`), the saturation index of the boundary cycle is `1`
(since `s² ∣ 3`). -/
theorem saturationIndex_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    ((projectivePlaneNinePoints F b hi c).squareZeroCycle
      (isNefSquareZero_projectivePlaneNinePoints F b hi c)).saturationIndex = 1 := by
  have hdvd := (projectivePlaneNinePoints F b hi c).saturationIndex_sq_dvd_of_isNefSquareZero
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)
  have hpos := ((projectivePlaneNinePoints F b hi c).squareZeroCycle
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)).saturationIndex_pos
  have hle : ((projectivePlaneNinePoints F b hi c).squareZeroCycle
      (isNefSquareZero_projectivePlaneNinePoints F b hi c)).saturationIndex ^ 2 ≤ 3 :=
    Nat.le_of_dvd (by decide) hdvd
  nlinarith

/-- Over any uncountable algebraically closed field of characteristic `≠ 2`,
`projectivePlaneNinePoints` (`A₂⁽¹⁾`) admits a toric seed on `Fin 9` realizing its signed and
unsigned cluster modular groups on `Pic(Y)`. -/
theorem exists_picardGroupEquivs_projectivePlaneNinePoints [Uncountable F] [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    ∃ R : SignedClusterModularGroup.FiniteMarkedReferenceFiber i 9
        (projectivePlaneNinePoints F b hi c).cycle,
      (R.basis = b ∨ R.basis = b.reindex (Equiv.swap 0 1)) ∧
        Nonempty (SignedClusterModularGroup.PicardGroupIdentification R
          (projectivePlaneNinePoints F b hi c).isEffectiveCartier_boundaryIdeal) :=
  (projectivePlaneNinePoints F b hi c).exists_picardGroupEquivs b hi
    (isNefSquareZero_projectivePlaneNinePoints F b hi c)

/-! ### `𝔽_0 = ℙ¹ × ℙ¹` blown up at `2 + 2 + 2 + 2` boundary points (`A₃⁽¹⁾`) -/

/-- **Concrete nef square-zero cycle pair (`A₃⁽¹⁾` on `𝔽_0`).** Blowing up two smooth points on
each of the four sides of `𝔽_0 = ℙ¹ × ℙ¹` produces a nef square-zero `CyclePair`. -/
theorem isNefSquareZero_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchZeroEightPoints F b hi c).IsNefSquareZero := by
  classical
  rw [isNefSquareZero_ofInternalBlowup_iff]
  obtain ⟨h0, h1, h2, h3⟩ := Fan.hirzebruch_rayBoundarySelfIntersection F b 0 hi
  intro j
  have hcard : (Finset.univ.filter fun t : Fin 8 ↦
      hirzebruchZeroEightRays b hi t = Fan.hirzebruchCyclicRays b 0 hi j).card = 2 := by
    have hfilt : (Finset.univ.filter fun t : Fin 8 ↦
        hirzebruchZeroEightRays b hi t = Fan.hirzebruchCyclicRays b 0 hi j) =
        Finset.univ.filter fun t : Fin 8 ↦ ((t.val / 2 : ℕ) : ZMod 4) = j := by
      ext t
      simp [hirzebruchZeroEightRays]
    rw [hfilt]
    fin_cases j <;> decide
  rw [hcard]
  fin_cases j
  · change (2 : ℤ) = (Fan.hirzebruch b 0 hi).rayBoundarySelfIntersection F _
      (Fan.hirzebruchCyclicRays b 0 hi 0) + 2
    omega
  · change (2 : ℤ) = (Fan.hirzebruch b 0 hi).rayBoundarySelfIntersection F _
      (Fan.hirzebruchCyclicRays b 0 hi 1) + 2
    omega
  · change (2 : ℤ) = (Fan.hirzebruch b 0 hi).rayBoundarySelfIntersection F _
      (Fan.hirzebruchCyclicRays b 0 hi 2) + 2
    omega
  · change (2 : ℤ) = (Fan.hirzebruch b 0 hi).rayBoundarySelfIntersection F _
      (Fan.hirzebruchCyclicRays b 0 hi 3) + 2
    omega

/-- On `hirzebruchZeroEightPoints`, `D² = 0`. -/
theorem classIntersectionNumber_boundary_self_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Chow.classIntersectionNumber F (hirzebruchZeroEightPoints F b hi c).surface
      (hirzebruchZeroEightPoints F b hi c).boundaryLineBundleClass
      (hirzebruchZeroEightPoints F b hi c).boundaryLineBundleClass = 0 :=
  (isNefSquareZero_hirzebruchZeroEightPoints F b hi c).self_intersection_eq_zero

/-- `hirzebruchZeroEightPoints` (`A₃⁽¹⁾`) has boundary complexity `8`. -/
theorem hasBoundaryComplexity_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchZeroEightPoints F b hi c).boundaryIdeal.HasBoundaryComplexity 8 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) _ _

/-- The anticanonical boundary class of `hirzebruchZeroEightPoints` is primitive. -/
theorem isPrimitive_boundaryLineBundleClass_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (hirzebruchZeroEightPoints F b hi c).boundaryLineBundleClass) :=
  (hirzebruchZeroEightPoints F b hi c).isPrimitive_boundaryLineBundleClass_of_isNefSquareZero
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- `hirzebruchZeroEightPoints` (`A₃⁽¹⁾`) is strictly non-toric (in any characteristic). -/
theorem not_exists_toric_pairIso_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (hirzebruchZeroEightPoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `hirzebruchZeroEightPoints` has signature `(1, 0, 9)`. -/
theorem signature_picardLattice_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchZeroEightPoints F b hi c).picardLattice.signature = (1, 0, 9) :=
  (hirzebruchZeroEightPoints F b hi c).signature_picardLattice_of_isNefSquareZero
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- On `hirzebruchZeroEightPoints` (`n = 4`), `rank D^⊥ = 6`. -/
theorem finrank_boundaryOrthogonal_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ (hirzebruchZeroEightPoints F b hi c).boundaryOrthogonal = 6 :=
  (hirzebruchZeroEightPoints F b hi c).finrank_boundaryOrthogonal_of_isNefSquareZero
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- On `hirzebruchZeroEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` has
rank `5` (and is even and negative definite, isometric to `-Q(D₅)`). -/
theorem finrank_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      ((hirzebruchZeroEightPoints F b hi c).reducedBoundaryOrthogonalLattice
        (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)) = 5 :=
  (hirzebruchZeroEightPoints F b hi c).finrank_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- On `hirzebruchZeroEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
negative definite. -/
theorem isNegDef_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchZeroEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)).IsNegDef :=
  (hirzebruchZeroEightPoints F b hi c).isNegDef_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- On `hirzebruchZeroEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
even. -/
theorem isEven_reducedBoundaryOrthogonal_hirzebruchZeroEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchZeroEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)).IsEven :=
  (hirzebruchZeroEightPoints F b hi c).isEven_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-- Over any uncountable algebraically closed field of characteristic `≠ 2`,
`hirzebruchZeroEightPoints` (`A₃⁽¹⁾`) admits a toric seed on `Fin 8` realizing its signed and
unsigned cluster modular groups on `Pic(Y)`. -/
theorem exists_picardGroupEquivs_hirzebruchZeroEightPoints [Uncountable F] [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ∃ R : SignedClusterModularGroup.FiniteMarkedReferenceFiber i 8
        (hirzebruchZeroEightPoints F b hi c).cycle,
      (R.basis = b ∨ R.basis = b.reindex (Equiv.swap 0 1)) ∧
        Nonempty (SignedClusterModularGroup.PicardGroupIdentification R
          (hirzebruchZeroEightPoints F b hi c).isEffectiveCartier_boundaryIdeal) :=
  (hirzebruchZeroEightPoints F b hi c).exists_picardGroupEquivs b hi
    (isNefSquareZero_hirzebruchZeroEightPoints F b hi c)

/-! ### `𝔽_1` blown up at `(2, 3, 2, 1)` boundary points (`A₃⁽¹⁾`) -/

/-- **Concrete nef square-zero cycle pair (`A₃⁽¹⁾` on `𝔽_1`).** Blowing up `(2, 3, 2, 1)` smooth
points on the four sides of `𝔽_1` produces a nef square-zero `CyclePair`. -/
theorem isNefSquareZero_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchOneEightPoints F b hi c).IsNefSquareZero := by
  classical
  rw [isNefSquareZero_ofInternalBlowup_iff]
  obtain ⟨h0, h1, h2, h3⟩ := Fan.hirzebruch_rayBoundarySelfIntersection F b 1 hi
  intro j
  have hfilt : (Finset.univ.filter fun t : Fin 8 ↦
      hirzebruchOneEightRays b hi t = Fan.hirzebruchCyclicRays b 1 hi j) =
      Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = j := by
    ext t
    simp [hirzebruchOneEightRays]
  rw [hfilt]
  fin_cases j
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 0).card = 2 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 0).card : ℤ) =
      (Fan.hirzebruch b 1 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 1 hi 0) + 2
    rw [hc, h0]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 1).card = 3 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 1).card : ℤ) =
      (Fan.hirzebruch b 1 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 1 hi 1) + 2
    rw [hc, h1]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 2).card = 2 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 2).card : ℤ) =
      (Fan.hirzebruch b 1 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 1 hi 2) + 2
    rw [hc, h2]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 3).card = 1 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 5 then 1
          else if t.val < 7 then 2 else 3) = 3).card : ℤ) =
      (Fan.hirzebruch b 1 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 1 hi 3) + 2
    rw [hc, h3]
    norm_num

/-- On `hirzebruchOneEightPoints`, `D² = 0`. -/
theorem classIntersectionNumber_boundary_self_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Chow.classIntersectionNumber F (hirzebruchOneEightPoints F b hi c).surface
      (hirzebruchOneEightPoints F b hi c).boundaryLineBundleClass
      (hirzebruchOneEightPoints F b hi c).boundaryLineBundleClass = 0 :=
  (isNefSquareZero_hirzebruchOneEightPoints F b hi c).self_intersection_eq_zero

/-- `hirzebruchOneEightPoints` (`A₃⁽¹⁾`) has boundary complexity `8`. -/
theorem hasBoundaryComplexity_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchOneEightPoints F b hi c).boundaryIdeal.HasBoundaryComplexity 8 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_hirzebruch b 1 hi)
    (Fan.isComplete_hirzebruch b 1 hi) b (Fan.hirzebruchCyclicRays b 1 hi)
    (Fan.hirzebruchCyclicRays_spec b 1 hi) _ _

/-- The anticanonical boundary class of `hirzebruchOneEightPoints` is primitive. -/
theorem isPrimitive_boundaryLineBundleClass_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (hirzebruchOneEightPoints F b hi c).boundaryLineBundleClass) :=
  (hirzebruchOneEightPoints F b hi c).isPrimitive_boundaryLineBundleClass_of_isNefSquareZero
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- `hirzebruchOneEightPoints` (`A₃⁽¹⁾`) is strictly non-toric (in any characteristic). -/
theorem not_exists_toric_pairIso_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (hirzebruchOneEightPoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_hirzebruch b 1 hi)
    (Fan.isComplete_hirzebruch b 1 hi) b (Fan.hirzebruchCyclicRays b 1 hi)
    (Fan.hirzebruchCyclicRays_spec b 1 hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `hirzebruchOneEightPoints` has signature `(1, 0, 9)`. -/
theorem signature_picardLattice_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchOneEightPoints F b hi c).picardLattice.signature = (1, 0, 9) :=
  (hirzebruchOneEightPoints F b hi c).signature_picardLattice_of_isNefSquareZero
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- On `hirzebruchOneEightPoints` (`n = 4`), `rank D^⊥ = 6`. -/
theorem finrank_boundaryOrthogonal_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ (hirzebruchOneEightPoints F b hi c).boundaryOrthogonal = 6 :=
  (hirzebruchOneEightPoints F b hi c).finrank_boundaryOrthogonal_of_isNefSquareZero
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- On `hirzebruchOneEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` has
rank `5` (and is even and negative definite). -/
theorem finrank_reducedBoundaryOrthogonal_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      ((hirzebruchOneEightPoints F b hi c).reducedBoundaryOrthogonalLattice
        (isNefSquareZero_hirzebruchOneEightPoints F b hi c)) = 5 :=
  (hirzebruchOneEightPoints F b hi c).finrank_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- On `hirzebruchOneEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
negative definite. -/
theorem isNegDef_reducedBoundaryOrthogonal_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchOneEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchOneEightPoints F b hi c)).IsNegDef :=
  (hirzebruchOneEightPoints F b hi c).isNegDef_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- On `hirzebruchOneEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
even. -/
theorem isEven_reducedBoundaryOrthogonal_hirzebruchOneEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchOneEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchOneEightPoints F b hi c)).IsEven :=
  (hirzebruchOneEightPoints F b hi c).isEven_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-- Over any uncountable algebraically closed field of characteristic `≠ 2`,
`hirzebruchOneEightPoints` (`A₃⁽¹⁾`) admits a toric seed on `Fin 8` realizing its signed and
unsigned cluster modular groups on `Pic(Y)`. -/
theorem exists_picardGroupEquivs_hirzebruchOneEightPoints [Uncountable F] [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ∃ R : SignedClusterModularGroup.FiniteMarkedReferenceFiber i 8
        (hirzebruchOneEightPoints F b hi c).cycle,
      (R.basis = b ∨ R.basis = b.reindex (Equiv.swap 0 1)) ∧
        Nonempty (SignedClusterModularGroup.PicardGroupIdentification R
          (hirzebruchOneEightPoints F b hi c).isEffectiveCartier_boundaryIdeal) :=
  (hirzebruchOneEightPoints F b hi c).exists_picardGroupEquivs b hi
    (isNefSquareZero_hirzebruchOneEightPoints F b hi c)

/-! ### `𝔽_2` blown up at `(2, 4, 2, 0)` boundary points (`A₃⁽¹⁾`) -/

/-- **Concrete nef square-zero cycle pair (`A₃⁽¹⁾` on `𝔽_2`).** Blowing up `(2, 4, 2, 0)` smooth
points on the four sides of `𝔽_2` (none on the `(-2)`-section) produces a nef square-zero
`CyclePair`. -/
theorem isNefSquareZero_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchTwoEightPoints F b hi c).IsNefSquareZero := by
  classical
  rw [isNefSquareZero_ofInternalBlowup_iff]
  obtain ⟨h0, h1, h2, h3⟩ := Fan.hirzebruch_rayBoundarySelfIntersection F b 2 hi
  intro j
  have hfilt : (Finset.univ.filter fun t : Fin 8 ↦
      hirzebruchTwoEightRays b hi t = Fan.hirzebruchCyclicRays b 2 hi j) =
      Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = j := by
    ext t
    simp [hirzebruchTwoEightRays]
  rw [hfilt]
  fin_cases j
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 0).card = 2 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 0).card : ℤ) =
      (Fan.hirzebruch b 2 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 2 hi 0) + 2
    rw [hc, h0]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 1).card = 4 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 1).card : ℤ) =
      (Fan.hirzebruch b 2 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 2 hi 1) + 2
    rw [hc, h1]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 2).card = 2 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 2).card : ℤ) =
      (Fan.hirzebruch b 2 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 2 hi 2) + 2
    rw [hc, h2]
    norm_num
  · have hc : (Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 3).card = 0 := by
      decide
    change ((Finset.univ.filter fun t : Fin 8 ↦
        (if t.val < 2 then (0 : ZMod 4) else if t.val < 6 then 1 else 2) = 3).card : ℤ) =
      (Fan.hirzebruch b 2 hi).rayBoundarySelfIntersection F _
        (Fan.hirzebruchCyclicRays b 2 hi 3) + 2
    rw [hc, h3]
    norm_num

/-- On `hirzebruchTwoEightPoints`, `D² = 0`. -/
theorem classIntersectionNumber_boundary_self_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Chow.classIntersectionNumber F (hirzebruchTwoEightPoints F b hi c).surface
      (hirzebruchTwoEightPoints F b hi c).boundaryLineBundleClass
      (hirzebruchTwoEightPoints F b hi c).boundaryLineBundleClass = 0 :=
  (isNefSquareZero_hirzebruchTwoEightPoints F b hi c).self_intersection_eq_zero

/-- `hirzebruchTwoEightPoints` (`A₃⁽¹⁾`) has boundary complexity `8`. -/
theorem hasBoundaryComplexity_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchTwoEightPoints F b hi c).boundaryIdeal.HasBoundaryComplexity 8 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_hirzebruch b 2 hi)
    (Fan.isComplete_hirzebruch b 2 hi) b (Fan.hirzebruchCyclicRays b 2 hi)
    (Fan.hirzebruchCyclicRays_spec b 2 hi) _ _

/-- The anticanonical boundary class of `hirzebruchTwoEightPoints` is primitive. -/
theorem isPrimitive_boundaryLineBundleClass_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (hirzebruchTwoEightPoints F b hi c).boundaryLineBundleClass) :=
  (hirzebruchTwoEightPoints F b hi c).isPrimitive_boundaryLineBundleClass_of_isNefSquareZero
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- `hirzebruchTwoEightPoints` (`A₃⁽¹⁾`) is strictly non-toric (in any characteristic). -/
theorem not_exists_toric_pairIso_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 8 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (hirzebruchTwoEightPoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_hirzebruch b 2 hi)
    (Fan.isComplete_hirzebruch b 2 hi) b (Fan.hirzebruchCyclicRays b 2 hi)
    (Fan.hirzebruchCyclicRays_spec b 2 hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `hirzebruchTwoEightPoints` has signature `(1, 0, 9)`. -/
theorem signature_picardLattice_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    (hirzebruchTwoEightPoints F b hi c).picardLattice.signature = (1, 0, 9) :=
  (hirzebruchTwoEightPoints F b hi c).signature_picardLattice_of_isNefSquareZero
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- On `hirzebruchTwoEightPoints` (`n = 4`), `rank D^⊥ = 6`. -/
theorem finrank_boundaryOrthogonal_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ (hirzebruchTwoEightPoints F b hi c).boundaryOrthogonal = 6 :=
  (hirzebruchTwoEightPoints F b hi c).finrank_boundaryOrthogonal_of_isNefSquareZero
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- On `hirzebruchTwoEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` has
rank `5` (and is even and negative definite). -/
theorem finrank_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    Module.finrank ℤ
      ((hirzebruchTwoEightPoints F b hi c).reducedBoundaryOrthogonalLattice
        (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)) = 5 :=
  (hirzebruchTwoEightPoints F b hi c).finrank_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- On `hirzebruchTwoEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
negative definite. -/
theorem isNegDef_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchTwoEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)).IsNegDef :=
  (hirzebruchTwoEightPoints F b hi c).isNegDef_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- On `hirzebruchTwoEightPoints` (`A₃⁽¹⁾`), the reduced orthogonal lattice `R = D^⊥ / ℤδ` is
even. -/
theorem isEven_reducedBoundaryOrthogonal_hirzebruchTwoEightPoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ((hirzebruchTwoEightPoints F b hi c).reducedBoundaryOrthogonalLattice
      (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)).IsEven :=
  (hirzebruchTwoEightPoints F b hi c).isEven_reducedBoundaryOrthogonalLattice
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

/-- Over any uncountable algebraically closed field of characteristic `≠ 2`,
`hirzebruchTwoEightPoints` (`A₃⁽¹⁾`) admits a toric seed on `Fin 8` realizing its signed and
unsigned cluster modular groups on `Pic(Y)`. -/
theorem exists_picardGroupEquivs_hirzebruchTwoEightPoints [Uncountable F] [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 8 → Fˣ) :
    ∃ R : SignedClusterModularGroup.FiniteMarkedReferenceFiber i 8
        (hirzebruchTwoEightPoints F b hi c).cycle,
      (R.basis = b ∨ R.basis = b.reindex (Equiv.swap 0 1)) ∧
        Nonempty (SignedClusterModularGroup.PicardGroupIdentification R
          (hirzebruchTwoEightPoints F b hi c).isEffectiveCartier_boundaryIdeal) :=
  (hirzebruchTwoEightPoints F b hi c).exists_picardGroupEquivs b hi
    (isNefSquareZero_hirzebruchTwoEightPoints F b hi c)

end AlgClosed

end QPainleve.CyclePair
