/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Examples
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.Internal.Period

import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Concrete non-toric log Calabi–Yau cycle pairs from internal blow-ups

Constructs and computes the invariants of standard non-toric log Calabi–Yau `CyclePair`s built by
internal blow-ups of `ℙ²` and `𝔽_0 = ℙ¹ × ℙ¹`, matching the concrete checks in Layers 7 (§7.2,
§7.4, §7.5, §7.6) of Tau Ceti's `LogCalabiYauPairs` roadmap:

1. **One point on a side of `ℙ²`** (`projectivePlaneOnePoint`): Picard rank `2`, `D² = 8`,
   `D^⊥ = ⊥`, root-free.
2. **One point on each side of `ℙ²`** (`projectivePlaneThreePoints`): Picard rank `4`, `D² = 6`,
   complexity `3`, `rank D^⊥ = 1`, self-intersection `-2` on the generator `(1, 1, 1) ∈ ker V`
   (matching the `(-2)`-class `h - E₁ - E₂ - E₃`), explicit period variation
   `(d 0 / c 0) * (d 1 / c 1) * (d 2 / c 2)`, and surjectivity onto `Fˣ`.
3. **Two opposite boundary points on `𝔽_0 = ℙ¹ × ℙ¹`** (`hirzebruchZeroTwoOppositePoints`):
   Picard rank `4`, `D² = 6`, complexity `2`, self-intersection `-2` on `(1, 1) ∈ ker V`,
   explicit period variation `(d 0 / c 0) * (d 1 / c 1)`, and surjectivity onto `Fˣ`.

## Main declarations

* `QPainleve.CyclePair.projectivePlaneOnePoint`: `ℙ²` blown up at one smooth boundary point,
  with Picard rank `2`, `D² = 8`, `D^⊥ = ⊥`, and root-freeness.
* `QPainleve.CyclePair.projectivePlaneThreePoints`: `ℙ²` blown up at one smooth point on each of
  the three sides (in clockwise order), with Picard rank `4`, `D² = 6`, complexity `3`,
  `rank D^⊥ = 1`, self-intersection `-2` on `(1, 1, 1)`, period variation, period surjectivity,
  root-freeness for every nontrivial period (`exists_isRootFree_projectivePlaneThreePoints`), and
  moduli distinction (`isEmpty_pairIso_projectivePlaneThreePoints_of_period_ne`,
  `exists_non_isomorphic_projectivePlaneThreePoints`).
* `QPainleve.CyclePair.hirzebruchZeroTwoOppositePoints`: `𝔽_0 = ℙ¹ × ℙ¹` blown up at two
  opposite smooth boundary points, with Picard rank `4`, `D² = 6`, complexity `2`,
  `rank D^⊥ = 1`, self-intersection `-2` on `(1, 1)`, period variation, period surjectivity,
  root-freeness for every nontrivial period (`exists_isRootFree_hirzebruchZeroTwoOppositePoints`),
  and moduli distinction (`isEmpty_pairIso_hirzebruchZeroTwoOppositePoints_of_period_ne`).
* `QPainleve.CyclePair.projectivePlaneNinePoints`: `ℙ²` blown up at three smooth points on each
  of its three sides (type `A₂⁽¹⁾`, Roadmap §8.1 check #4), verified to be nef square-zero with
  Picard rank `10`, signature `(1, 0, 9)`, `D² = 0`, `rank D^⊥ = 7`, reduced orthogonal rank `6`,
  and saturation index `1`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module Multiplicative QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric
open scoped TensorProduct

universe u

namespace QPainleve.CyclePair

section GeneralField

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The three rays of `ℙ²` listed in clockwise order starting at `b 0`:
`0 ↦ b 0`, `1 ↦ -b 0 - b 1`, `2 ↦ b 1`. -/
def projectivePlaneClockwiseRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 3 → (Fan.projectiveSpace b hi).Ray :=
  fun j ↦ Fan.projectivePlaneCyclicRays b hi (TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 3) j)

@[simp]
theorem projectivePlaneClockwiseRays_zero (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    projectivePlaneClockwiseRays b hi 0 = Fan.projectivePlaneCyclicRays b hi 0 := by
  simp [projectivePlaneClockwiseRays]

@[simp]
theorem projectivePlaneClockwiseRays_one (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    projectivePlaneClockwiseRays b hi 1 = Fan.projectivePlaneCyclicRays b hi 2 := by
  simp only [projectivePlaneClockwiseRays, TauCeti.zmodTorsorClockwiseEquiv_apply, Fin.val_one,
    Nat.cast_one, vadd_eq_add, add_zero]
  congr 1

@[simp]
theorem projectivePlaneClockwiseRays_two (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    projectivePlaneClockwiseRays b hi 2 = Fan.projectivePlaneCyclicRays b hi 1 := by
  simp only [projectivePlaneClockwiseRays, TauCeti.zmodTorsorClockwiseEquiv_apply, Fin.val_two,
    Nat.cast_ofNat, vadd_eq_add, add_zero]
  congr 1

/-- The two opposite rays `b 0` and `-b 0` of `𝔽_0 = ℙ¹ × ℙ¹`. -/
def hirzebruchZeroOppositeRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 2 → (Fan.hirzebruch b 0 hi).Ray :=
  ![Fan.hirzebruchCyclicRays b 0 hi 0, Fan.hirzebruchCyclicRays b 0 hi 2]

/-- `ℙ²` blown up at one smooth boundary point on the side `b 0` with parameter `c ∈ Fˣ`. -/
abbrev projectivePlaneOnePoint (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fˣ) :
    CyclePair F 3 :=
  ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi) (Fan.isComplete_projectiveSpace b hi) b
    (Fan.projectivePlaneCyclicRays b hi) (Fan.projectivePlaneCyclicRays_spec b hi)
    (fun _ : Fin 1 ↦ Fan.projectivePlaneCyclicRays b hi 0) (fun _ ↦ c)

/-- `ℙ²` blown up at one smooth boundary point has Picard rank `2`. -/
theorem finrank_picard_projectivePlaneOnePoint (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) (c : Fˣ) :
    Module.finrank ℤ (Additive (LineBundleClass (projectivePlaneOnePoint F b hi c).surface)) = 2 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- `ℙ²` blown up at one smooth boundary point on each of the three coordinate lines (ordered
clockwise with parameters `c : Fin 3 → Fˣ`). -/
abbrev projectivePlaneThreePoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 3 → Fˣ) : CyclePair F 3 :=
  ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi) (Fan.isComplete_projectiveSpace b hi) b
    (Fan.projectivePlaneCyclicRays b hi) (Fan.projectivePlaneCyclicRays_spec b hi)
    (projectivePlaneClockwiseRays b hi) c

/-- `ℙ²` blown up at one point on each of its three sides has Picard rank `4`. -/
theorem finrank_picard_projectivePlaneThreePoints (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    Module.finrank ℤ (Additive (LineBundleClass (projectivePlaneThreePoints F b hi c).surface)) =
      4 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite smooth boundary points (on rays `b 0` and `-b 0`)
with parameters `c : Fin 2 → Fˣ`. -/
abbrev hirzebruchZeroTwoOppositePoints (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 2 → Fˣ) : CyclePair F 4 :=
  ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi) (Fan.isComplete_hirzebruch b 0 hi) b
    (Fan.hirzebruchCyclicRays b 0 hi) (Fan.hirzebruchCyclicRays_spec b 0 hi)
    (hirzebruchZeroOppositeRays b hi) c

/-- `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points has Picard rank `4`. -/
theorem finrank_picard_hirzebruchZeroTwoOppositePoints (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    Module.finrank ℤ
        (Additive (LineBundleClass (hirzebruchZeroTwoOppositePoints F b hi c).surface)) =
      4 :=
  finrank_picard_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) _ _

/-- The nine-ray assignment blowing up three smooth points on each of the three sides of `ℙ²`
(type `A₂⁽¹⁾`, Roadmap §8.1 check #4). -/
def projectivePlaneNineRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Fin 9 → (Fan.projectiveSpace b hi).Ray :=
  fun t ↦ Fan.projectivePlaneCyclicRays b hi (t.val / 3 : ℕ)

/-- Blowing up three smooth points on each of the three sides of `ℙ²` (nine points total) yields a
nef square-zero log Calabi–Yau `CyclePair` of type `A₂⁽¹⁾` (Picard rank `10`, signature `(1, 0, 9)`,
`D² = 0`, `rank D^⊥ = 7`, `rank R = 6`, saturation index `1`). -/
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

end GeneralField

section AlgClosed

variable (F : Type) [Field F] [IsAlgClosed F] {N V : Type}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- On `ℙ²` blown up at one smooth boundary point, `D² = 8`. -/
theorem classIntersectionNumber_boundary_self_projectivePlaneOnePoint
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fˣ) :
    Chow.classIntersectionNumber F (projectivePlaneOnePoint F b hi c).surface
      (projectivePlaneOnePoint F b hi c).boundaryLineBundleClass
      (projectivePlaneOnePoint F b hi c).boundaryLineBundleClass = 8 :=
  classIntersectionNumber_boundary_self_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- On `ℙ²` blown up at one smooth boundary point, `D^⊥ = ⊥`. -/
@[simp]
theorem boundaryOrthogonal_projectivePlaneOnePoint_eq_bot
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fˣ) :
    (projectivePlaneOnePoint F b hi c).boundaryOrthogonal = ⊥ :=
  boundaryOrthogonal_ofInternalBlowup_eq_bot F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _ le_rfl

/-- `ℙ²` blown up at one smooth boundary point is root-free. -/
theorem isRootFree_projectivePlaneOnePoint
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fˣ) :
    (projectivePlaneOnePoint F b hi c).IsRootFree :=
  isRootFree_ofInternalBlowup_of_le_one F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _ le_rfl

/-- The generator `(1, 1, 1)` of the charge relation kernel for `projectivePlaneThreePoints`. -/
def projectivePlaneThreePointsCharge (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    LinearMap.ker (Fintype.linearCombination ℤ
      (Fan.Ray.primitiveGenerator ∘ projectivePlaneClockwiseRays b hi)) :=
  ⟨fun _ ↦ 1, by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_three]
    simp only [Function.comp_apply, one_zsmul, projectivePlaneClockwiseRays_zero,
      projectivePlaneClockwiseRays_one, projectivePlaneClockwiseRays_two,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_zero,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_one,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_two]
    abel⟩

/-- On `ℙ²` blown up at one point on each side, `D² = 6`. -/
theorem classIntersectionNumber_boundary_self_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    Chow.classIntersectionNumber F (projectivePlaneThreePoints F b hi c).surface
      (projectivePlaneThreePoints F b hi c).boundaryLineBundleClass
      (projectivePlaneThreePoints F b hi c).boundaryLineBundleClass = 6 :=
  classIntersectionNumber_boundary_self_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- `ℙ²` blown up at one point on each side has boundary complexity `3`. -/
theorem hasBoundaryComplexity_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    (projectivePlaneThreePoints F b hi c).boundaryIdeal.HasBoundaryComplexity 3 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _

/-- On `ℙ²` blown up at one point on each side, the boundary orthogonal complement `D^⊥` has
rank `1`. -/
theorem finrank_boundaryOrthogonal_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    Module.finrank ℤ (projectivePlaneThreePoints F b hi c).boundaryOrthogonal = 1 := by
  refine finrank_boundaryOrthogonal_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) _ _ ?_
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ k : Fin 2, (b.baseChange ℚ).repr x k • (b.baseChange ℚ) k :=
    ((b.baseChange ℚ).sum_repr x).symm
  rw [hx]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  fin_cases k
  · refine Submodule.subset_span ⟨(0 : Fin 3), ?_⟩
    simp [Basis.baseChange_apply]
  · refine Submodule.subset_span ⟨(2 : Fin 3), ?_⟩
    simp [Basis.baseChange_apply]

/-- On `ℙ²` blown up at one point on each side, the class corresponding to `(1, 1, 1) ∈ ker V`
(namely `h - E₁ - E₂ - E₃`) has self-intersection `-2`. -/
theorem intersectionBilinForm_projectivePlaneThreePointsCharge_self
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    let P := projectivePlaneThreePoints F b hi c
    let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
      (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
      (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
    let α := T.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi)
    Chow.intersectionBilinForm F P.surface α.val α.val = -2 := by
  let P := projectivePlaneThreePoints F b hi c
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
  let α := T.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi)
  have hmono : Monotone ((TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 3)).symm ∘
      (Fan.projectivePlaneCyclicRays b hi).symm ∘ projectivePlaneClockwiseRays b hi) := by
    convert monotone_id (α := Fin 3) using 1
    ext j
    simp only [projectivePlaneClockwiseRays, Function.comp_apply, Equiv.symm_apply_apply, id_eq]
  have hord := T.orderedForm_boundaryOrthogonalEquivRelation (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) 0 hmono α α
  rw [LinearEquiv.apply_symm_apply] at hord
  have h00 : b.det.toMultilinearMap.toBilinMap (b 0) (b 0) = 0 :=
    b.det.isAlt_toBilinMap (b 0)
  have h11 : b.det.toMultilinearMap.toBilinMap (b 1) (b 1) = 0 :=
    b.det.isAlt_toBilinMap (b 1)
  have h01 : b.det.toMultilinearMap.toBilinMap (b 0) (b 1) = 1 := by
    rw [MultilinearMap.toBilinMap_apply]
    have : ![b 0, b 1] = b := by
      ext k
      fin_cases k <;> rfl
    change b.det ![b 0, b 1] = 1
    rw [this, b.det_self]
  have hval : LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
      (Fan.Ray.primitiveGenerator ∘ projectivePlaneClockwiseRays b hi)
      (projectivePlaneThreePointsCharge b hi).val
      (projectivePlaneThreePointsCharge b hi).val = 2 := by
    simp only [LinearMap.BilinForm.orderedForm_def, Matrix.toBilin'_apply',
      projectivePlaneThreePointsCharge, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
      LinearMap.BilinForm.orderedFormMatrix_apply]
    simp only [Fin.isValue, show ¬((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show ¬((1 : Fin 3) < 0) by decide,
      show ¬((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
      show ¬((2 : Fin 3) < 0) by decide, show ¬((2 : Fin 3) < 1) by decide,
      show ¬((2 : Fin 3) < 2) by decide, ↓reduceIte, Fin.reduceEq, one_mul, mul_one, add_zero,
      zero_add, Function.comp_apply, projectivePlaneClockwiseRays_zero,
      projectivePlaneClockwiseRays_one, projectivePlaneClockwiseRays_two,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_zero,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_one,
      Fan.primitiveGenerator_projectivePlaneCyclicRays_two, map_sub, map_neg,
      LinearMap.sub_apply, LinearMap.neg_apply, h00, h11, h01]
    ring
  linarith

/-- Variation of the period on `ℙ²` blown up at one point on each side: changing center
parameters from `d` to `c` rescales the period of `(1, 1, 1)` by
`(d 0 / c 0) * (d 1 / c 1) * (d 2 / c 2)`. -/
theorem period_projectivePlaneThreePoints_div [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c d : Fin 3 → Fˣ) :
    let Pc := projectivePlaneThreePoints F b hi c
    let Pd := projectivePlaneThreePoints F b hi d
    let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
      (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
      (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
    let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
      (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
      (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) d
    let x := projectivePlaneThreePointsCharge b hi
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) /
      Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) =
      (d 0 / c 0) * (d 1 / c 1) * (d 2 / c 2) := by
  have h := period_ofInternalBlowup_div F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c d
    (projectivePlaneThreePointsCharge b hi)
  simpa only [projectivePlaneThreePointsCharge, Fin.prod_univ_three, zpow_one] using h

/-- **Period surjectivity on `ℙ²` blown up at one point on each side:** every `t ∈ Fˣ` is realized
as the period of the `(-2)`-class `h - E₁ - E₂ - E₃` for some choice of center parameters
`c : Fin 3 → Fˣ`. -/
theorem exists_projectivePlaneThreePoints_period [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (t : Fˣ) :
    ∃ c : Fin 3 → Fˣ,
      let P := projectivePlaneThreePoints F b hi c
      let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
        (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
        (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
      P.period (ofAdd (T.boundaryOrthogonalEquivRelation.symm
        (projectivePlaneThreePointsCharge b hi))) = t := by
  let W := LinearMap.ker (Fintype.linearCombination ℤ
    (Fan.Ray.primitiveGenerator ∘ projectivePlaneClockwiseRays b hi))
  let φ : Multiplicative W →* Fˣ :=
    { toFun := fun x ↦ t ^ ((x.toAdd : Fin 3 → ℤ) 0)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
  obtain ⟨c, hc⟩ := exists_ofInternalBlowup_period F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) φ
  refine ⟨c, ?_⟩
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
  have h := hc (T.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi))
  rw [LinearEquiv.apply_symm_apply] at h
  simpa [φ, projectivePlaneThreePointsCharge] using h

private theorem eq_smul_projectivePlaneThreePointsCharge
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (x : LinearMap.ker (Fintype.linearCombination ℤ
      (Fan.Ray.primitiveGenerator ∘ projectivePlaneClockwiseRays b hi))) :
    x = (x : Fin 3 → ℤ) 0 • projectivePlaneThreePointsCharge b hi := by
  have hx := x.property
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_three] at hx
  simp only [Function.comp_apply, projectivePlaneClockwiseRays_zero,
    projectivePlaneClockwiseRays_one, projectivePlaneClockwiseRays_two,
    Fan.primitiveGenerator_projectivePlaneCyclicRays_zero,
    Fan.primitiveGenerator_projectivePlaneCyclicRays_one,
    Fan.primitiveGenerator_projectivePlaneCyclicRays_two] at hx
  have h0 := congrArg (b.repr · 0) hx
  have h1 := congrArg (b.repr · 1) hx
  simp only [map_add, map_sub, map_neg, map_zsmul, map_zero, add_apply, sub_apply,
    neg_apply, smul_apply, zero_apply, Basis.repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero] at h0 h1
  ext j
  fin_cases j <;> simp [projectivePlaneThreePointsCharge] <;> omega

/-- **Root-free non-toric blow-up of `ℙ²`.** For any `t ∈ Fˣ` with `t ≠ 1`, there exist center
parameters `c : Fin 3 → Fˣ` realizing period `t` on `(1, 1, 1)` such that the resulting log
Calabi–Yau cycle pair `projectivePlaneThreePoints F b hi c` is root-free (matching the
non-collinear case in Gross–Hacking–Keel). -/
theorem exists_isRootFree_projectivePlaneThreePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {t : Fˣ} (ht : t ≠ 1) :
    ∃ c : Fin 3 → Fˣ,
      let P := projectivePlaneThreePoints F b hi c
      let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
        (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
        (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
      P.period (ofAdd (T.boundaryOrthogonalEquivRelation.symm
        (projectivePlaneThreePointsCharge b hi))) = t ∧ P.IsRootFree := by
  obtain ⟨c, hc⟩ := exists_projectivePlaneThreePoints_period F b hi t
  refine ⟨c, hc, ?_⟩
  let P := projectivePlaneThreePoints F b hi c
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
  let α := T.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi)
  have hαsq : Chow.intersectionBilinForm F P.surface α.val α.val = -2 :=
    intersectionBilinForm_projectivePlaneThreePointsCharge_self F b hi c
  refine P.isRootFree_of_period_ne_one fun y hy ↦ ?_
  have hy_eq : y = (T.boundaryOrthogonalEquivRelation y : Fin 3 → ℤ) 0 • α := by
    apply T.boundaryOrthogonalEquivRelation.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact eq_smul_projectivePlaneThreePointsCharge b hi (T.boundaryOrthogonalEquivRelation y)
  set m : ℤ := (T.boundaryOrthogonalEquivRelation y : Fin 3 → ℤ) 0
  have hsq : m * m * (-2) = -2 := by
    rw [hy_eq, Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hαsq] at hy
    simpa [smul_eq_mul, mul_assoc] using hy
  have hm : m = 1 ∨ m = -1 := by
    have hm2 : m * m = 1 := by omega
    exact mul_self_eq_one_iff.mp hm2
  rw [hy_eq, ofAdd_zsmul, map_zpow, hc]
  rcases hm with hm | hm
  · simpa [hm] using ht
  · simpa [hm] using inv_ne_one.mpr ht

/-- **Period invariance up to inversion under any surface-pair isomorphism.** If two three-point
internal blow-ups of `ℙ²` are isomorphic as surface pairs (regardless of how the boundary cycle is
permuted or reversed), their periods on the generator `(1, 1, 1)` are equal or mutually inverse. -/
theorem period_eq_or_eq_inv_of_pairIso_projectivePlaneThreePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {c d : Fin 3 → Fˣ}
    (e : (projectivePlaneThreePoints F b hi c).pair ≅
      (projectivePlaneThreePoints F b hi d).pair) :
    let Pc := projectivePlaneThreePoints F b hi c
    let Pd := projectivePlaneThreePoints F b hi d
    let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
      (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
      (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
    let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
      (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
      (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) d
    let x := projectivePlaneThreePointsCharge b hi
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) =
      Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) ∨
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) =
      (Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)))⁻¹ := by
  let Pc := projectivePlaneThreePoints F b hi c
  let Pd := projectivePlaneThreePoints F b hi d
  let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
  let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) d
  let αc := Tc.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi)
  let αd := Td.boundaryOrthogonalEquivRelation.symm (projectivePlaneThreePointsCharge b hi)
  let φ := Pc.pairIsoBoundaryOrthogonalIsometry Pd.toNumberedSurfacePair e
  let β : Pc.boundaryOrthogonal := φ αd
  have hβsq : Chow.intersectionBilinForm F Pc.surface β.val β.val = -2 := by
    have hmap := φ.map_app αd αd
    change Chow.intersectionBilinForm F Pc.surface β.val β.val =
      Chow.intersectionBilinForm F Pd.surface αd.val αd.val at hmap
    exact hmap.trans (intersectionBilinForm_projectivePlaneThreePointsCharge_self F b hi d)
  have hαcsq : Chow.intersectionBilinForm F Pc.surface αc.val αc.val = -2 :=
    intersectionBilinForm_projectivePlaneThreePointsCharge_self F b hi c
  have hβ_eq : β = (Tc.boundaryOrthogonalEquivRelation β : Fin 3 → ℤ) 0 • αc := by
    apply Tc.boundaryOrthogonalEquivRelation.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact eq_smul_projectivePlaneThreePointsCharge b hi (Tc.boundaryOrthogonalEquivRelation β)
  set m : ℤ := (Tc.boundaryOrthogonalEquivRelation β : Fin 3 → ℤ) 0
  have hsq : m * m * (-2) = -2 := by
    rw [hβ_eq, Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hαcsq] at hβsq
    simpa [smul_eq_mul, mul_assoc] using hβsq
  have hm : m = 1 ∨ m = -1 := mul_self_eq_one_iff.mp (by omega)
  have hper := Pc.period_pairIsoBoundaryOrthogonalIsometry (Q := Pd) e αd
  change Pc.period (ofAdd β) = _ at hper
  rw [hβ_eq, ofAdd_zsmul, map_zpow] at hper
  rcases hm with hm | hm <;>
    rcases Int.units_eq_one_or (DihedralGroup.cycleOrientationSign
      ((SurfacePair.boundaryIso e).boundaryCycleAction Pc.cycle Pd.cycle)) with hs | hs
  · left; simpa [hm, hs] using hper
  · right; simpa [hm, hs] using hper
  · right; simpa [hm, hs] using congrArg Inv.inv hper
  · left; simpa [hm, hs] using congrArg Inv.inv hper

/-- **Moduli distinction for `ℙ²` blown up at three boundary points.** Two three-point internal
blow-ups of `ℙ²` whose periods on `(1, 1, 1)` are neither equal nor mutually inverse are not
isomorphic as surface pairs. -/
theorem isEmpty_pairIso_projectivePlaneThreePoints_of_period_ne [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {c d : Fin 3 → Fˣ}
    (hne :
      let Pc := projectivePlaneThreePoints F b hi c
      let Pd := projectivePlaneThreePoints F b hi d
      let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
        (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
        (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) c
      let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
        (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
        (Fan.projectivePlaneCyclicRays_spec b hi) (projectivePlaneClockwiseRays b hi) d
      let x := projectivePlaneThreePointsCharge b hi
      Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) ≠
        Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) ∧
      Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) ≠
        (Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)))⁻¹) :
    IsEmpty ((projectivePlaneThreePoints F b hi c).pair ≅
      (projectivePlaneThreePoints F b hi d).pair) :=
  ⟨fun e ↦ (period_eq_or_eq_inv_of_pairIso_projectivePlaneThreePoints F b hi e).elim hne.1 hne.2⟩

/-- For any two units `t₁, t₂ ∈ Fˣ` with `t₁ ≠ t₂` and `t₁ ≠ t₂⁻¹`, there exist two three-point
internal blow-ups of `ℙ²` (with identical fan, rays, Picard rank `4`, `D² = 6`, complexity `3`,
and `rank D^⊥ = 1`) that are non-isomorphic as surface pairs. -/
theorem exists_non_isomorphic_projectivePlaneThreePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {t₁ t₂ : Fˣ}
    (h₁ : t₁ ≠ t₂) (h₂ : t₁ ≠ t₂⁻¹) :
    ∃ c₁ c₂ : Fin 3 → Fˣ,
      IsEmpty ((projectivePlaneThreePoints F b hi c₁).pair ≅
        (projectivePlaneThreePoints F b hi c₂).pair) := by
  obtain ⟨c₁, hc₁⟩ := exists_projectivePlaneThreePoints_period F b hi t₁
  obtain ⟨c₂, hc₂⟩ := exists_projectivePlaneThreePoints_period F b hi t₂
  refine ⟨c₁, c₂, isEmpty_pairIso_projectivePlaneThreePoints_of_period_ne F b hi ?_⟩
  dsimp only at hc₁ hc₂ ⊢
  rw [hc₁, hc₂]
  exact ⟨h₁, h₂⟩

/-- The generator `(1, 1)` of the charge relation kernel for `hirzebruchZeroTwoOppositePoints`. -/
def hirzebruchZeroTwoOppositePointsCharge (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    LinearMap.ker (Fintype.linearCombination ℤ
      (Fan.Ray.primitiveGenerator ∘ hirzebruchZeroOppositeRays b hi)) :=
  ⟨fun _ ↦ 1, by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two]
    change (1 : ℤ) • (Fan.hirzebruchCyclicRays b 0 hi 0).primitiveGenerator +
      (1 : ℤ) • (Fan.hirzebruchCyclicRays b 0 hi 2).primitiveGenerator = 0
    simp only [one_zsmul, Fan.primitiveGenerator_hirzebruchCyclicRays_zero,
      Fan.primitiveGenerator_hirzebruchCyclicRays_two, zero_smul, sub_zero, add_neg_cancel]⟩

/-- On `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points, `D² = 6`. -/
theorem classIntersectionNumber_boundary_self_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    Chow.classIntersectionNumber F (hirzebruchZeroTwoOppositePoints F b hi c).surface
      (hirzebruchZeroTwoOppositePoints F b hi c).boundaryLineBundleClass
      (hirzebruchZeroTwoOppositePoints F b hi c).boundaryLineBundleClass = 6 :=
  classIntersectionNumber_boundary_self_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) _ _

/-- `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points has boundary complexity `2`. -/
theorem hasBoundaryComplexity_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    (hirzebruchZeroTwoOppositePoints F b hi c).boundaryIdeal.HasBoundaryComplexity 2 :=
  hasBoundaryComplexity_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) _ _

/-- On `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points, the class corresponding to
`(1, 1) ∈ ker V` has self-intersection `-2`. -/
theorem intersectionBilinForm_hirzebruchZeroTwoOppositePointsCharge_self
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    let P := hirzebruchZeroTwoOppositePoints F b hi c
    let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
      (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
      (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
    let α := T.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi)
    Chow.intersectionBilinForm F P.surface α.val α.val = -2 := by
  let P := hirzebruchZeroTwoOppositePoints F b hi c
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
  let α := T.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi)
  have hmono : Monotone ((TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 4)).symm ∘
      (Fan.hirzebruchCyclicRays b 0 hi).symm ∘ hirzebruchZeroOppositeRays b hi) := by
    intro j l hjl
    have h0 : (TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 4)).symm (0 : ZMod 4) = 0 :=
      (TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 4)).symm_apply_eq.mpr (by simp)
    have h2 : (TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 4)).symm (2 : ZMod 4) = 2 :=
      (TauCeti.zmodTorsorClockwiseEquiv (0 : ZMod 4)).symm_apply_eq.mpr (by
        simp only [Fin.isValue, TauCeti.zmodTorsorClockwiseEquiv_apply, Fin.coe_ofNat_eq_mod,
          Nat.reduceMod, Nat.cast_ofNat, vadd_eq_add, add_zero]
        decide)
    fin_cases j <;> fin_cases l
    · exact le_rfl
    · simp [hirzebruchZeroOppositeRays, h0, h2]
    · exact absurd hjl (by decide)
    · exact le_rfl
  have hord := T.orderedForm_boundaryOrthogonalEquivRelation (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) 0 hmono α α
  rw [LinearEquiv.apply_symm_apply] at hord
  have hval : LinearMap.BilinForm.orderedForm b.det.toMultilinearMap.toBilinMap
      (Fan.Ray.primitiveGenerator ∘ hirzebruchZeroOppositeRays b hi)
      (hirzebruchZeroTwoOppositePointsCharge b hi).val
      (hirzebruchZeroTwoOppositePointsCharge b hi).val = 2 := by
    simp only [LinearMap.BilinForm.orderedForm_def, Matrix.toBilin'_apply',
      hirzebruchZeroTwoOppositePointsCharge, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      LinearMap.BilinForm.orderedFormMatrix_apply]
    simp only [Fin.isValue, show ¬((0 : Fin 2) < 0) by decide, show (0 : Fin 2) < 1 by decide,
      show ¬((1 : Fin 2) < 0) by decide, show ¬((1 : Fin 2) < 1) by decide, ↓reduceIte,
      Fin.reduceEq, one_mul, mul_one, zero_add]
    have h0 : (hirzebruchZeroOppositeRays b hi 0).primitiveGenerator = b 0 := by
      change (Fan.hirzebruchCyclicRays b 0 hi 0).primitiveGenerator = b 0
      simp
    have h1 : (hirzebruchZeroOppositeRays b hi 1).primitiveGenerator = -b 0 := by
      change (Fan.hirzebruchCyclicRays b 0 hi 2).primitiveGenerator = -b 0
      simp
    have h00 : b.det.toMultilinearMap.toBilinMap (b 0) (b 0) = 0 :=
      b.det.isAlt_toBilinMap (b 0)
    have hd01 : b.det.toMultilinearMap.toBilinMap (b 0) (-b 0) = 0 := by
      rw [map_neg, h00, neg_zero]
    simp only [Function.comp_apply, h0, h1, hd01]
    ring
  linarith

/-- Variation of the period on `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points: changing
center parameters from `d` to `c` rescales the period of `(1, 1)` by `(d 0 / c 0) * (d 1 / c 1)`.
-/
theorem period_hirzebruchZeroTwoOppositePoints_div [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c d : Fin 2 → Fˣ) :
    let Pc := hirzebruchZeroTwoOppositePoints F b hi c
    let Pd := hirzebruchZeroTwoOppositePoints F b hi d
    let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
      (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
      (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
    let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
      (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
      (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) d
    let x := hirzebruchZeroTwoOppositePointsCharge b hi
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) /
      Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) =
      (d 0 / c 0) * (d 1 / c 1) := by
  have h := period_ofInternalBlowup_div F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c d
    (hirzebruchZeroTwoOppositePointsCharge b hi)
  simpa only [hirzebruchZeroTwoOppositePointsCharge, Fin.prod_univ_two, zpow_one] using h

/-- **Period surjectivity on `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points:** every
`t ∈ Fˣ` is realized as the period of `(1, 1) ∈ ker V` for some choice of center parameters
`c : Fin 2 → Fˣ`. -/
theorem exists_hirzebruchZeroTwoOppositePoints_period [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (t : Fˣ) :
    ∃ c : Fin 2 → Fˣ,
      let P := hirzebruchZeroTwoOppositePoints F b hi c
      let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
        (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
        (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
      P.period (ofAdd (T.boundaryOrthogonalEquivRelation.symm
        (hirzebruchZeroTwoOppositePointsCharge b hi))) = t := by
  let W := LinearMap.ker (Fintype.linearCombination ℤ
    (Fan.Ray.primitiveGenerator ∘ hirzebruchZeroOppositeRays b hi))
  let φ : Multiplicative W →* Fˣ :=
    { toFun := fun x ↦ t ^ ((x.toAdd : Fin 2 → ℤ) 0)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
  obtain ⟨c, hc⟩ := exists_ofInternalBlowup_period F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) φ
  refine ⟨c, ?_⟩
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
  have h := hc (T.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi))
  rw [LinearEquiv.apply_symm_apply] at h
  simpa [φ, hirzebruchZeroTwoOppositePointsCharge] using h

private theorem eq_smul_hirzebruchZeroTwoOppositePointsCharge
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (x : LinearMap.ker (Fintype.linearCombination ℤ
      (Fan.Ray.primitiveGenerator ∘ hirzebruchZeroOppositeRays b hi))) :
    x = (x : Fin 2 → ℤ) 0 • hirzebruchZeroTwoOppositePointsCharge b hi := by
  have hx := x.property
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two] at hx
  have h0r : (hirzebruchZeroOppositeRays b hi 0).primitiveGenerator = b 0 := by
    change (Fan.hirzebruchCyclicRays b 0 hi 0).primitiveGenerator = b 0
    simp
  have h1r : (hirzebruchZeroOppositeRays b hi 1).primitiveGenerator = -b 0 := by
    change (Fan.hirzebruchCyclicRays b 0 hi 2).primitiveGenerator = -b 0
    simp
  simp only [Function.comp_apply, h0r, h1r] at hx
  have h0 := congrArg (b.repr · 0) hx
  simp only [map_add, map_neg, map_zsmul, map_zero, add_apply, neg_apply,
    smul_apply, zero_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h0
  ext j
  fin_cases j
  · simp [hirzebruchZeroTwoOppositePointsCharge]
  · simp [hirzebruchZeroTwoOppositePointsCharge]
    omega

/-- On `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points, the boundary orthogonal
complement `D^⊥` has rank `1`. -/
theorem finrank_boundaryOrthogonal_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    Module.finrank ℤ (hirzebruchZeroTwoOppositePoints F b hi c).boundaryOrthogonal = 1 := by
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
  let e : LinearMap.ker (Fintype.linearCombination ℤ
      (Fan.Ray.primitiveGenerator ∘ hirzebruchZeroOppositeRays b hi)) ≃ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ (x : Fin 2 → ℤ) 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun m ↦ m • hirzebruchZeroTwoOppositePointsCharge b hi
      left_inv := fun x ↦ (eq_smul_hirzebruchZeroTwoOppositePointsCharge b hi x).symm
      right_inv := fun m ↦ by simp [hirzebruchZeroTwoOppositePointsCharge] }
  rw [(T.boundaryOrthogonalEquivRelation.trans e).finrank_eq, Module.finrank_self]

/-- **Root-free non-toric blow-up of `𝔽_0 = ℙ¹ × ℙ¹`.** For any `t ∈ Fˣ` with `t ≠ 1`, there exist
center parameters `c : Fin 2 → Fˣ` realizing period `t` on `(1, 1)` such that
`hirzebruchZeroTwoOppositePoints F b hi c` is root-free. -/
theorem exists_isRootFree_hirzebruchZeroTwoOppositePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {t : Fˣ} (ht : t ≠ 1) :
    ∃ c : Fin 2 → Fˣ,
      let P := hirzebruchZeroTwoOppositePoints F b hi c
      let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
        (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
        (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
      P.period (ofAdd (T.boundaryOrthogonalEquivRelation.symm
        (hirzebruchZeroTwoOppositePointsCharge b hi))) = t ∧ P.IsRootFree := by
  obtain ⟨c, hc⟩ := exists_hirzebruchZeroTwoOppositePoints_period F b hi t
  refine ⟨c, hc, ?_⟩
  let P := hirzebruchZeroTwoOppositePoints F b hi c
  let T := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
  let α := T.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi)
  have hαsq : Chow.intersectionBilinForm F P.surface α.val α.val = -2 :=
    intersectionBilinForm_hirzebruchZeroTwoOppositePointsCharge_self F b hi c
  refine P.isRootFree_of_period_ne_one fun y hy ↦ ?_
  have hy_eq : y = (T.boundaryOrthogonalEquivRelation y : Fin 2 → ℤ) 0 • α := by
    apply T.boundaryOrthogonalEquivRelation.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact eq_smul_hirzebruchZeroTwoOppositePointsCharge b hi (T.boundaryOrthogonalEquivRelation y)
  set m : ℤ := (T.boundaryOrthogonalEquivRelation y : Fin 2 → ℤ) 0
  have hsq : m * m * (-2) = -2 := by
    rw [hy_eq, Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hαsq] at hy
    simpa [smul_eq_mul, mul_assoc] using hy
  have hm : m = 1 ∨ m = -1 := by
    have hm2 : m * m = 1 := by omega
    exact mul_self_eq_one_iff.mp hm2
  rw [hy_eq, ofAdd_zsmul, map_zpow, hc]
  rcases hm with hm | hm
  · simpa [hm] using ht
  · simpa [hm] using inv_ne_one.mpr ht

/-- **Period invariance up to inversion under any surface-pair isomorphism** for `𝔽_0 = ℙ¹ × ℙ¹`
blown up at two opposite smooth boundary points. -/
theorem period_eq_or_eq_inv_of_pairIso_hirzebruchZeroTwoOppositePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {c d : Fin 2 → Fˣ}
    (e : (hirzebruchZeroTwoOppositePoints F b hi c).pair ≅
      (hirzebruchZeroTwoOppositePoints F b hi d).pair) :
    let Pc := hirzebruchZeroTwoOppositePoints F b hi c
    let Pd := hirzebruchZeroTwoOppositePoints F b hi d
    let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
      (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
      (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
    let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
      (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
      (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) d
    let x := hirzebruchZeroTwoOppositePointsCharge b hi
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) =
      Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) ∨
    Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) =
      (Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)))⁻¹ := by
  let Pc := hirzebruchZeroTwoOppositePoints F b hi c
  let Pd := hirzebruchZeroTwoOppositePoints F b hi d
  let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
  let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) d
  let αc := Tc.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi)
  let αd := Td.boundaryOrthogonalEquivRelation.symm (hirzebruchZeroTwoOppositePointsCharge b hi)
  let φ := Pc.pairIsoBoundaryOrthogonalIsometry Pd.toNumberedSurfacePair e
  let β : Pc.boundaryOrthogonal := φ αd
  have hβsq : Chow.intersectionBilinForm F Pc.surface β.val β.val = -2 := by
    have hmap := φ.map_app αd αd
    change Chow.intersectionBilinForm F Pc.surface β.val β.val =
      Chow.intersectionBilinForm F Pd.surface αd.val αd.val at hmap
    exact hmap.trans (intersectionBilinForm_hirzebruchZeroTwoOppositePointsCharge_self F b hi d)
  have hαcsq : Chow.intersectionBilinForm F Pc.surface αc.val αc.val = -2 :=
    intersectionBilinForm_hirzebruchZeroTwoOppositePointsCharge_self F b hi c
  have hβ_eq : β = (Tc.boundaryOrthogonalEquivRelation β : Fin 2 → ℤ) 0 • αc := by
    apply Tc.boundaryOrthogonalEquivRelation.injective
    rw [map_zsmul, LinearEquiv.apply_symm_apply]
    exact eq_smul_hirzebruchZeroTwoOppositePointsCharge b hi (Tc.boundaryOrthogonalEquivRelation β)
  set m : ℤ := (Tc.boundaryOrthogonalEquivRelation β : Fin 2 → ℤ) 0
  have hsq : m * m * (-2) = -2 := by
    rw [hβ_eq, Submodule.coe_smul_of_tower, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hαcsq] at hβsq
    simpa [smul_eq_mul, mul_assoc] using hβsq
  have hm : m = 1 ∨ m = -1 := mul_self_eq_one_iff.mp (by omega)
  have hper := Pc.period_pairIsoBoundaryOrthogonalIsometry (Q := Pd) e αd
  change Pc.period (ofAdd β) = _ at hper
  rw [hβ_eq, ofAdd_zsmul, map_zpow] at hper
  rcases hm with hm | hm <;>
    rcases Int.units_eq_one_or (DihedralGroup.cycleOrientationSign
      ((SurfacePair.boundaryIso e).boundaryCycleAction Pc.cycle Pd.cycle)) with hs | hs
  · left; simpa [hm, hs] using hper
  · right; simpa [hm, hs] using hper
  · right; simpa [hm, hs] using congrArg Inv.inv hper
  · left; simpa [hm, hs] using congrArg Inv.inv hper

/-- **Moduli distinction for `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points.** Two
choices of parameters whose periods on `(1, 1)` are neither equal nor mutually inverse yield
non-isomorphic surface pairs. -/
theorem isEmpty_pairIso_hirzebruchZeroTwoOppositePoints_of_period_ne [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {c d : Fin 2 → Fˣ}
    (hne :
      let Pc := hirzebruchZeroTwoOppositePoints F b hi c
      let Pd := hirzebruchZeroTwoOppositePoints F b hi d
      let Tc := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
        (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
        (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) c
      let Td := toricPresentation_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
        (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
        (Fan.hirzebruchCyclicRays_spec b 0 hi) (hirzebruchZeroOppositeRays b hi) d
      let x := hirzebruchZeroTwoOppositePointsCharge b hi
      Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) ≠
        Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)) ∧
      Pc.period (ofAdd (Tc.boundaryOrthogonalEquivRelation.symm x)) ≠
        (Pd.period (ofAdd (Td.boundaryOrthogonalEquivRelation.symm x)))⁻¹) :
    IsEmpty ((hirzebruchZeroTwoOppositePoints F b hi c).pair ≅
      (hirzebruchZeroTwoOppositePoints F b hi d).pair) :=
  ⟨fun e ↦
    (period_eq_or_eq_inv_of_pairIso_hirzebruchZeroTwoOppositePoints F b hi e).elim hne.1 hne.2⟩

/-- For any two units `t₁, t₂ ∈ Fˣ` with `t₁ ≠ t₂` and `t₁ ≠ t₂⁻¹`, there exist two two-point
internal blow-ups of `𝔽_0 = ℙ¹ × ℙ¹` at opposite boundary rays (with identical fan, rays, Picard
rank `4`, `D² = 6`, complexity `2`, and `rank D^⊥ = 1`) that are non-isomorphic as surface
pairs. -/
theorem exists_non_isomorphic_hirzebruchZeroTwoOppositePoints [NeZero (2 : F)]
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) {t₁ t₂ : Fˣ}
    (h₁ : t₁ ≠ t₂) (h₂ : t₁ ≠ t₂⁻¹) :
    ∃ c₁ c₂ : Fin 2 → Fˣ,
      IsEmpty ((hirzebruchZeroTwoOppositePoints F b hi c₁).pair ≅
        (hirzebruchZeroTwoOppositePoints F b hi c₂).pair) := by
  obtain ⟨c₁, hc₁⟩ := exists_hirzebruchZeroTwoOppositePoints_period F b hi t₁
  obtain ⟨c₂, hc₂⟩ := exists_hirzebruchZeroTwoOppositePoints_period F b hi t₂
  refine ⟨c₁, c₂, isEmpty_pairIso_hirzebruchZeroTwoOppositePoints_of_period_ne F b hi ?_⟩
  dsimp only at hc₁ hc₂ ⊢
  rw [hc₁, hc₂]
  exact ⟨h₁, h₂⟩

/-- `ℙ²` blown up at one smooth boundary point is strictly non-toric (in any characteristic). -/
theorem not_exists_toric_pairIso_projectivePlaneOnePoint
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (projectivePlaneOnePoint F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `ℙ²` blown up at one boundary point has signature `(1, 0, 1)`. -/
theorem signature_picardLattice_projectivePlaneOnePoint
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fˣ) :
    (projectivePlaneOnePoint F b hi c).picardLattice.signature = (1, 0, 1) := by
  rw [(projectivePlaneOnePoint F b hi c).signature_picardLattice,
    (projectivePlaneOnePoint F b hi c).picardLatticeCarrierEquiv.symm.finrank_eq,
    finrank_picard_projectivePlaneOnePoint F b hi c]

/-- `ℙ²` blown up at one smooth point on each side is strictly non-toric (in any
characteristic). -/
theorem not_exists_toric_pairIso_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 3 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (projectivePlaneThreePoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `ℙ²` blown up at three boundary points has signature
`(1, 0, 3)`. -/
theorem signature_picardLattice_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    (projectivePlaneThreePoints F b hi c).picardLattice.signature = (1, 0, 3) := by
  rw [(projectivePlaneThreePoints F b hi c).signature_picardLattice,
    (projectivePlaneThreePoints F b hi c).picardLatticeCarrierEquiv.symm.finrank_eq,
    finrank_picard_projectivePlaneThreePoints F b hi c]

/-- The anticanonical boundary class on `ℙ²` blown up at three boundary points is primitive. -/
theorem isPrimitive_boundaryLineBundleClass_projectivePlaneThreePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 3 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (projectivePlaneThreePoints F b hi c).boundaryLineBundleClass) :=
  (projectivePlaneThreePoints F b hi c).isPrimitive_boundaryLineBundleClass_of_square_lt_eight
    (by rw [classIntersectionNumber_boundary_self_projectivePlaneThreePoints]; norm_num)

/-- `𝔽_0 = ℙ¹ × ℙ¹` blown up at two opposite boundary points is strictly non-toric (in any
characteristic). -/
theorem not_exists_toric_pairIso_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (c : Fin 2 → Fˣ) {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
    {i' : N' →+ V'} (b' : Basis (Fin 2) ℤ N') :
    ¬ ∃ (Ψ : Fan i') (hΨ : Ψ.IsRegular) (hcΨ : Ψ.IsComplete),
      Nonempty ((SurfacePair.ofToricFan F hΨ hcΨ b').pair ≅
        (hirzebruchZeroTwoOppositePoints F b hi c).pair) :=
  not_exists_toric_pairIso_ofInternalBlowup F (Fan.isRegular_hirzebruch b 0 hi)
    (Fan.isComplete_hirzebruch b 0 hi) b (Fan.hirzebruchCyclicRays b 0 hi)
    (Fan.hirzebruchCyclicRays_spec b 0 hi) (by norm_num) _ _ b'

/-- The Picard integral lattice of `𝔽_0` blown up at two opposite boundary points has signature
`(1, 0, 3)`. -/
theorem signature_picardLattice_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    (hirzebruchZeroTwoOppositePoints F b hi c).picardLattice.signature = (1, 0, 3) := by
  rw [(hirzebruchZeroTwoOppositePoints F b hi c).signature_picardLattice,
    (hirzebruchZeroTwoOppositePoints F b hi c).picardLatticeCarrierEquiv.symm.finrank_eq,
    finrank_picard_hirzebruchZeroTwoOppositePoints F b hi c]

/-- The anticanonical boundary class on `𝔽_0` blown up at two opposite boundary points is
primitive. -/
theorem isPrimitive_boundaryLineBundleClass_hirzebruchZeroTwoOppositePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 2 → Fˣ) :
    TauCeti.IsPrimitive
      (Additive.ofMul (hirzebruchZeroTwoOppositePoints F b hi c).boundaryLineBundleClass) :=
  (hirzebruchZeroTwoOppositePoints F b hi c).isPrimitive_boundaryLineBundleClass_of_square_lt_eight
    (by rw [classIntersectionNumber_boundary_self_hirzebruchZeroTwoOppositePoints]; norm_num)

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

/-- On `ℙ²` blown up at three points per side, `D² = 0`. -/
theorem classIntersectionNumber_boundary_self_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    Chow.classIntersectionNumber F (projectivePlaneNinePoints F b hi c).surface
      (projectivePlaneNinePoints F b hi c).boundaryLineBundleClass
      (projectivePlaneNinePoints F b hi c).boundaryLineBundleClass = 0 :=
  (isNefSquareZero_projectivePlaneNinePoints F b hi c).self_intersection_eq_zero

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
rank `6`, is negative definite, and is even (isometric to `-Q(E₆)`). -/
theorem finrank_reducedBoundaryOrthogonal_projectivePlaneNinePoints
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) (c : Fin 9 → Fˣ) :
    let h := isNefSquareZero_projectivePlaneNinePoints F b hi c
    let P := projectivePlaneNinePoints F b hi c
    Module.finrank ℤ
      ((P.picardLattice.isotropicQuotient (P.squareZeroCycle h).nullClass).restrict
        (P.squareZeroCycle h).isotropicQuotientOrthogonal) = 6 :=
  (projectivePlaneNinePoints F b hi c).finrank_reducedBoundaryOrthogonal_of_isNefSquareZero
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

end AlgClosed

end QPainleve.CyclePair
