/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Lattice
public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.LogCalabiYau
public import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Construction
public import QPainleve.Geometry.Toric.Algebraic.Surface.ProjectivePlane.Ray

/-!
# Concrete toric log Calabi–Yau cycle pairs: `ℙ²` and Hirzebruch surfaces `𝔽_k`

Packages the projective plane `ℙ²` (with its coordinate triangle) and every Hirzebruch surface
`𝔽_k` (with its four-component toric boundary) as concrete log Calabi–Yau `CyclePair`s, and
computes their boundary self-intersections (`(1, 1, 1)` on `ℙ²`, `(0, k, 0, -k)` on `𝔽_k`),
canonical self-intersections (`K_{ℙ²}² = 9`, `K_{𝔽_k}² = 8`), and root-freeness.

## Main declarations

* `TauCeti.Toric.Fan.projectivePlaneCyclicRays`,
  `TauCeti.Toric.Fan.projectivePlane_rayBoundarySelfIntersection`, and
  `TauCeti.Toric.Fan.projectivePlane_classIntersectionNumber_canonical_self`: boundary numbering,
  self-intersections `D_j² = 1`, and `K_{ℙ²}² = 9`.
* `TauCeti.Toric.Fan.hirzebruchCyclicRays`,
  `TauCeti.Toric.Fan.hirzebruch_rayBoundarySelfIntersection`, and
  `TauCeti.Toric.Fan.hirzebruch_classIntersectionNumber_canonical_self`: boundary numbering,
  self-intersections `(0, k, 0, -k)`, and `K_{𝔽_k}² = 8`.
* `QPainleve.CyclePair.projectivePlane`,
  `QPainleve.CyclePair.boundaryOrthogonal_projectivePlane_eq_bot`,
  `QPainleve.CyclePair.isRootFree_projectivePlane`,
  `QPainleve.CyclePair.finrank_picard_projectivePlane`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_projectivePlane`,
  `QPainleve.CyclePair.hasBoundaryComplexity_projectivePlane`, and
  `QPainleve.CyclePair.signature_picardLattice_projectivePlane`.
* `QPainleve.CyclePair.hirzebruch`,
  `QPainleve.CyclePair.boundaryOrthogonal_hirzebruch_eq_bot`,
  `QPainleve.CyclePair.isRootFree_hirzebruch`,
  `QPainleve.CyclePair.finrank_picard_hirzebruch`,
  `QPainleve.CyclePair.classIntersectionNumber_boundary_self_hirzebruch`,
  `QPainleve.CyclePair.hasBoundaryComplexity_hirzebruch`, and
  `QPainleve.CyclePair.signature_picardLattice_hirzebruch`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module QPainleve
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.Toric.Fan

variable {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private def zmodThreeEquivOptionFinTwo : ZMod 3 ≃ Option (Fin 2) where
  toFun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
  invFun
    | some 0 => 0
    | some 1 => 1
    | none => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv o := by
    cases o with
    | none => rfl
    | some j => fin_cases j <;> rfl

/-- Positively oriented cyclic numbering of the three rays of `Fan.projectiveSpace b hi`:
`0 ↦ b 0`, `1 ↦ b 1`, `2 ↦ -b 0 - b 1`. -/
def projectivePlaneCyclicRays (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    ZMod 3 ≃ (projectiveSpace b hi).Ray :=
  zmodThreeEquivOptionFinTwo.trans (projectivePlaneRayEquiv b hi)

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_zero (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 0).primitiveGenerator = b 0 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo]

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_one (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 1).primitiveGenerator = b 1 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo]

@[simp]
theorem primitiveGenerator_projectivePlaneCyclicRays_two (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlaneCyclicRays b hi 2).primitiveGenerator = -b 0 - b 1 := by
  simp [projectivePlaneCyclicRays, zmodThreeEquivOptionFinTwo, Fin.sum_univ_two, sub_eq_add_neg,
    add_comm]

/-- Consecutive rays in `projectivePlaneCyclicRays` have determinant `1` and span a cone. -/
theorem projectivePlaneCyclicRays_spec (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (j : ZMod 3) :
    b.detDualEquiv (projectivePlaneCyclicRays b hi j).primitiveGenerator
        (projectivePlaneCyclicRays b hi (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : (projectiveSpace b hi).cones,
        (projectivePlaneCyclicRays b hi j).toCone ≤ σ ∧
        (projectivePlaneCyclicRays b hi (j + 1)).toCone ≤ σ := by
  have hne : projectivePlaneCyclicRays b hi j ≠ projectivePlaneCyclicRays b hi (j + 1) := by
    intro h
    have := (projectivePlaneCyclicRays b hi).injective h
    have h1 : (1 : ZMod 3) = 0 := by linear_combination -this
    exact (by decide : (1 : ZMod 3) ≠ 0) h1
  refine ⟨?_, exists_cone_projectivePlane_of_ray_ne b hi hne⟩
  have h10 : b.detDualEquiv (b 1) (b 0) = -1 := by
    rw [b.detDualEquiv_swap, b.detDualEquiv_apply_basis_zero_one]
  fin_cases j
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 0).primitiveGenerator
      (projectivePlaneCyclicRays b hi 1).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
      primitiveGenerator_projectivePlaneCyclicRays_one, b.detDualEquiv_apply_basis_zero_one]
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 1).primitiveGenerator
      (projectivePlaneCyclicRays b hi 2).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_one,
      primitiveGenerator_projectivePlaneCyclicRays_two, map_sub, map_neg,
      b.detDualEquiv_self, h10]
    ring
  · change b.detDualEquiv (projectivePlaneCyclicRays b hi 2).primitiveGenerator
      (projectivePlaneCyclicRays b hi 0).primitiveGenerator = 1
    simp only [primitiveGenerator_projectivePlaneCyclicRays_two,
      primitiveGenerator_projectivePlaneCyclicRays_zero, map_sub, map_neg,
      LinearMap.sub_apply, LinearMap.neg_apply, b.detDualEquiv_self, h10]
    ring

/-- Every toric boundary component of `ℙ²` has self-intersection `1`. -/
theorem projectivePlane_rayBoundarySelfIntersection (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i)
    (j : ZMod 3) :
    letI : SmoothOfRelativeDimension 2 ((projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F)) :=
      (isRegular_projectiveSpace b hi).smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
    letI : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
      (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectiveSpace b hi).rayBoundarySelfIntersection F (isRegular_projectiveSpace b hi)
      (projectivePlaneCyclicRays b hi j) = 1 := by
  let : SmoothOfRelativeDimension 2 ((projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F)) :=
    (isRegular_projectiveSpace b hi).smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
  let : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
    (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
      (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
  rw [(projectiveSpace b hi).rayBoundarySelfIntersection_eq_neg_wallCoeff F
    (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectivePlaneCyclicRays b hi) (projectivePlaneCyclicRays_spec b hi) j]
  have hrel :
      (projectivePlaneCyclicRays b hi (j - 1)).primitiveGenerator +
        (projectivePlaneCyclicRays b hi (j + 1)).primitiveGenerator =
          (-1 : ℤ) • (projectivePlaneCyclicRays b hi j).primitiveGenerator := by
    fin_cases j
    · change (projectivePlaneCyclicRays b hi 2).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 1).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 0).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
    · change (projectivePlaneCyclicRays b hi 0).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 2).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 1).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
    · change (projectivePlaneCyclicRays b hi 1).primitiveGenerator +
        (projectivePlaneCyclicRays b hi 0).primitiveGenerator =
        (-1 : ℤ) • (projectivePlaneCyclicRays b hi 2).primitiveGenerator
      simp only [primitiveGenerator_projectivePlaneCyclicRays_zero,
        primitiveGenerator_projectivePlaneCyclicRays_one,
        primitiveGenerator_projectivePlaneCyclicRays_two, neg_one_zsmul]
      abel
  have hwall : ((projectiveSpace b hi).rayCycleOfCyclicRays b (projectivePlaneCyclicRays b hi)
      (fun l ↦ (projectivePlaneCyclicRays_spec b hi l).1)).wallCoeff j = -1 :=
    (RayCycle.wallCoeff_unique _ j (by
      simpa only [rayCycleOfCyclicRays_apply, vadd_eq_add, add_comm (-1 : ZMod 3),
        add_comm (1 : ZMod 3), ← sub_eq_add_neg] using hrel)).symm
  rw [hwall, neg_neg]

/-- On `ℙ²`, the canonical self-intersection is `K_{ℙ²}² = 9`. -/
theorem projectivePlane_classIntersectionNumber_canonical_self (F : Type u) [Field F]
    [PerfectField F] [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    letI : SmoothOfRelativeDimension 2 ((projectiveSpace b hi).finiteFanScheme F ↘ Spec (.of F)) :=
      (isRegular_projectiveSpace b hi).smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty (projectiveSpace b hi).cones := (isComplete_projectiveSpace b hi).nonempty_cones
    letI : ((projectiveSpace b hi).finiteFanScheme F).IsProjectiveOver F :=
      (projectiveSpace b hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    Chow.classIntersectionNumber F ((projectiveSpace b hi).finiteFanScheme F)
        (LineBundleClass.mk (Scheme.canonicalBundle F ((projectiveSpace b hi).finiteFanScheme F) 2))
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((projectiveSpace b hi).finiteFanScheme F) 2)) = 9 := by
  rw [(projectiveSpace b hi).classIntersectionNumber_canonical_self F
    (isRegular_projectiveSpace b hi) (isComplete_projectiveSpace b hi) b
    (projectivePlaneCyclicRays b hi) (projectivePlaneCyclicRays_spec b hi)]
  simp only [projectivePlane_rayBoundarySelfIntersection F b hi]
  decide

private def zmodFourToHirzebruchFin4 : ZMod 4 ≃ Fin 4 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

/-- Positively oriented cyclic numbering of the four rays of Tau Ceti's Hirzebruch fan
`Fan.hirzebruch b k hi`: `0 ↦ b 0`, `1 ↦ b 1`, `2 ↦ -b 0 - k • b 1`, `3 ↦ -b 1`. -/
def hirzebruchCyclicRays (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    ZMod 4 ≃ (Fan.hirzebruch b k hi).Ray :=
  zmodFourToHirzebruchFin4.trans (hirzebruchRayEquiv b k hi)

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_zero (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 0).primitiveGenerator = b 0 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_one (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 1).primitiveGenerator = b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_two (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 2).primitiveGenerator = -b 0 - k • b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

@[simp]
theorem primitiveGenerator_hirzebruchCyclicRays_three (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruchCyclicRays b k hi 3).primitiveGenerator = -b 1 := by
  simp [hirzebruchCyclicRays, zmodFourToHirzebruchFin4]

/-- Consecutive rays in `hirzebruchCyclicRays` have determinant `1` and span a cone. -/
theorem hirzebruchCyclicRays_spec (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i)
    (j : ZMod 4) :
    b.detDualEquiv (hirzebruchCyclicRays b k hi j).primitiveGenerator
        (hirzebruchCyclicRays b k hi (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : (Fan.hirzebruch b k hi).cones,
        (hirzebruchCyclicRays b k hi j).toCone ≤ σ ∧
        (hirzebruchCyclicRays b k hi (j + 1)).toCone ≤ σ := by
  have mkCone (a c : Fin 4) (hadm : HirzebruchAdmissible {a, c}) :
      ∃ σ : (Fan.hirzebruch b k hi).cones,
        (hirzebruchRayEquiv b k hi a).toCone ≤ σ ∧
        (hirzebruchRayEquiv b k hi c).toCone ≤ σ := by
    refine ⟨⟨hirzebruchCone b k i {a, c}, (mem_hirzebruch_cones b k hi).mpr ⟨{a, c}, hadm, rfl⟩⟩,
      ?_, ?_⟩
    · change (hirzebruchRayEquiv b k hi a).toCone.val ≤ hirzebruchCone b k i {a, c}
      rw [hirzebruchRayEquiv_apply, hirzebruchRay_toCone_val]
      exact hirzebruchCone_mono b k (by simp)
    · change (hirzebruchRayEquiv b k hi c).toCone.val ≤ hirzebruchCone b k i {a, c}
      rw [hirzebruchRayEquiv_apply, hirzebruchRay_toCone_val]
      exact hirzebruchCone_mono b k (by simp)
  have h10 : b.detDualEquiv (b 1) (b 0) = -1 := by
    rw [b.detDualEquiv_swap, b.detDualEquiv_apply_basis_zero_one]
  fin_cases j
  · refine ⟨?_, mkCone 0 1 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 0).primitiveGenerator
      (hirzebruchCyclicRays b k hi 1).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
      primitiveGenerator_hirzebruchCyclicRays_one, b.detDualEquiv_apply_basis_zero_one]
  · refine ⟨?_, mkCone 1 3 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 1).primitiveGenerator
      (hirzebruchCyclicRays b k hi 2).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_one,
      primitiveGenerator_hirzebruchCyclicRays_two, map_sub, map_neg, map_zsmul,
      b.detDualEquiv_self, h10, smul_eq_mul]
    ring
  · refine ⟨?_, mkCone 3 2 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 2).primitiveGenerator
      (hirzebruchCyclicRays b k hi 3).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_two,
      primitiveGenerator_hirzebruchCyclicRays_three, map_sub, map_neg, map_zsmul,
      LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      b.detDualEquiv_self, b.detDualEquiv_apply_basis_zero_one, smul_eq_mul]
    ring
  · refine ⟨?_, mkCone 2 0 (by simp [hirzebruchAdmissible_iff])⟩
    change b.detDualEquiv (hirzebruchCyclicRays b k hi 3).primitiveGenerator
      (hirzebruchCyclicRays b k hi 0).primitiveGenerator = 1
    simp only [primitiveGenerator_hirzebruchCyclicRays_three,
      primitiveGenerator_hirzebruchCyclicRays_zero, map_neg, LinearMap.neg_apply, h10]
    ring

/-- The four toric boundary components of `𝔽_k` have self-intersections `(0, k, 0, -k)`. -/
theorem hirzebruch_rayBoundarySelfIntersection (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    letI : SmoothOfRelativeDimension 2 ((Fan.hirzebruch b k hi).finiteFanScheme F ↘ Spec (.of F)) :=
      (isRegular_hirzebruch b k hi).smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty (Fan.hirzebruch b k hi).cones :=
      (isComplete_hirzebruch b k hi).nonempty_cones
    letI : ((Fan.hirzebruch b k hi).finiteFanScheme F).IsProjectiveOver F :=
      (Fan.hirzebruch b k hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
    (Fan.hirzebruch b k hi).rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi 0) = 0 ∧
      (Fan.hirzebruch b k hi).rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi 1) = k ∧
      (Fan.hirzebruch b k hi).rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi 2) = 0 ∧
      (Fan.hirzebruch b k hi).rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi 3) = -k := by
  let Φ := Fan.hirzebruch b k hi
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    (isRegular_hirzebruch b k hi).smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := (isComplete_hirzebruch b k hi).nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F
      (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
  have hwall (j : ZMod 4) (c : ℤ)
      (hrel : (hirzebruchCyclicRays b k hi (j - 1)).primitiveGenerator +
        (hirzebruchCyclicRays b k hi (j + 1)).primitiveGenerator =
          c • (hirzebruchCyclicRays b k hi j).primitiveGenerator) :
      Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
        (hirzebruchCyclicRays b k hi j) = -c := by
    rw [Φ.rayBoundarySelfIntersection_eq_neg_wallCoeff F (isRegular_hirzebruch b k hi)
      (isComplete_hirzebruch b k hi) b (hirzebruchCyclicRays b k hi)
      (hirzebruchCyclicRays_spec b k hi) j]
    have hwall : (Φ.rayCycleOfCyclicRays b (hirzebruchCyclicRays b k hi)
        (fun l ↦ (hirzebruchCyclicRays_spec b k hi l).1)).wallCoeff j = c :=
      (RayCycle.wallCoeff_unique _ j (by
        simpa only [rayCycleOfCyclicRays_apply, vadd_eq_add, add_comm (-1 : ZMod 4),
          add_comm (1 : ZMod 4), ← sub_eq_add_neg] using hrel)).symm
    rw [hwall]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hwall 0 0 (by
      change (hirzebruchCyclicRays b k hi 3).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 1).primitiveGenerator =
        (0 : ℤ) • (hirzebruchCyclicRays b k hi 0).primitiveGenerator
      simp)
  · simpa using hwall 1 (-k) (by
      change (hirzebruchCyclicRays b k hi 0).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 2).primitiveGenerator =
        (-k) • (hirzebruchCyclicRays b k hi 1).primitiveGenerator
      simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
        primitiveGenerator_hirzebruchCyclicRays_one,
        primitiveGenerator_hirzebruchCyclicRays_two, neg_smul]
      abel)
  · simpa using hwall 2 0 (by
      change (hirzebruchCyclicRays b k hi 1).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 3).primitiveGenerator =
        (0 : ℤ) • (hirzebruchCyclicRays b k hi 2).primitiveGenerator
      simp)
  · simpa using hwall 3 k (by
      change (hirzebruchCyclicRays b k hi 2).primitiveGenerator +
        (hirzebruchCyclicRays b k hi 0).primitiveGenerator =
        k • (hirzebruchCyclicRays b k hi 3).primitiveGenerator
      simp only [primitiveGenerator_hirzebruchCyclicRays_zero,
        primitiveGenerator_hirzebruchCyclicRays_two,
        primitiveGenerator_hirzebruchCyclicRays_three, smul_neg]
      abel)

/-- On every Hirzebruch surface `𝔽_k`, the canonical self-intersection is `K_{𝔽_k}² = 8`. -/
theorem hirzebruch_classIntersectionNumber_canonical_self (F : Type u) [Field F] [PerfectField F]
    [IsSepClosed F] (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    letI : SmoothOfRelativeDimension 2 ((Fan.hirzebruch b k hi).finiteFanScheme F ↘ Spec (.of F)) :=
      (isRegular_hirzebruch b k hi).smoothOfRelativeDimension_finiteFanScheme F b
    letI : Nonempty (Fan.hirzebruch b k hi).cones :=
      (isComplete_hirzebruch b k hi).nonempty_cones
    letI : ((Fan.hirzebruch b k hi).finiteFanScheme F).IsProjectiveOver F :=
      (Fan.hirzebruch b k hi).isProjectiveOver_finiteFanScheme_of_isComplete F
        (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
    Chow.classIntersectionNumber F ((Fan.hirzebruch b k hi).finiteFanScheme F)
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((Fan.hirzebruch b k hi).finiteFanScheme F) 2))
        (LineBundleClass.mk
          (Scheme.canonicalBundle F ((Fan.hirzebruch b k hi).finiteFanScheme F) 2)) = 8 := by
  let Φ := Fan.hirzebruch b k hi
  let : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme F ↘ Spec (.of F)) :=
    (isRegular_hirzebruch b k hi).smoothOfRelativeDimension_finiteFanScheme F b
  let : Nonempty Φ.cones := (isComplete_hirzebruch b k hi).nonempty_cones
  let : (Φ.finiteFanScheme F).IsProjectiveOver F :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete F
      (isRegular_hirzebruch b k hi) (isComplete_hirzebruch b k hi) b
  obtain ⟨h0, h1, h2, h3⟩ := hirzebruch_rayBoundarySelfIntersection F b k hi
  rw [Φ.classIntersectionNumber_canonical_self F (isRegular_hirzebruch b k hi)
    (isComplete_hirzebruch b k hi) b (hirzebruchCyclicRays b k hi)
    (hirzebruchCyclicRays_spec b k hi)]
  change (∑ j : Fin 4, (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi (j : ZMod 4)))) = 8
  rw [Fin.sum_univ_four]
  change (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 0)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 1)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 2)) +
    (2 + Φ.rayBoundarySelfIntersection F (isRegular_hirzebruch b k hi)
      (hirzebruchCyclicRays b k hi 3)) = 8
  rw [h0, h1, h2, h3]
  ring

end TauCeti.Toric.Fan

namespace QPainleve.CyclePair

open TauCeti.Toric

variable (F : Type u) [Field F] [PerfectField F] [IsSepClosed F] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The projective plane `ℙ²` with its coordinate triangle as a log Calabi–Yau `CyclePair`. -/
abbrev projectivePlane (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    CyclePair F 3 :=
  ofToricFan F (Fan.isRegular_projectiveSpace b hi) (Fan.isComplete_projectiveSpace b hi) b
    (Fan.projectivePlaneCyclicRays b hi) (Fan.projectivePlaneCyclicRays_spec b hi)

/-- The boundary orthogonal complement of `ℙ²` with its coordinate triangle is trivial. -/
@[simp]
theorem boundaryOrthogonal_projectivePlane_eq_bot (b : Basis (Fin 2) ℤ N)
    (hi : IsIntegralLattice i) :
    (projectivePlane F b hi).boundaryOrthogonal = ⊥ :=
  boundaryOrthogonal_ofToricFan_eq_bot F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi)

/-- `ℙ²` with its coordinate triangle is root-free (contains no internal `(-2)`-curves). -/
theorem isRootFree_projectivePlane (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    (projectivePlane F b hi).IsRootFree :=
  isRootFree_ofToricFan F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi)

/-- The Hirzebruch surface `𝔽_k` with its four-component toric boundary as a log Calabi–Yau
`CyclePair`. -/
abbrev hirzebruch (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    CyclePair F 4 :=
  ofToricFan F (Fan.isRegular_hirzebruch b k hi) (Fan.isComplete_hirzebruch b k hi) b
    (Fan.hirzebruchCyclicRays b k hi) (Fan.hirzebruchCyclicRays_spec b k hi)

/-- The boundary orthogonal complement of `𝔽_k` with its toric boundary is trivial. -/
@[simp]
theorem boundaryOrthogonal_hirzebruch_eq_bot (b : Basis (Fin 2) ℤ N) (k : ℤ)
    (hi : IsIntegralLattice i) :
    (hirzebruch F b k hi).boundaryOrthogonal = ⊥ :=
  boundaryOrthogonal_ofToricFan_eq_bot F (Fan.isRegular_hirzebruch b k hi)
    (Fan.isComplete_hirzebruch b k hi) b (Fan.hirzebruchCyclicRays b k hi)
    (Fan.hirzebruchCyclicRays_spec b k hi)

/-- Every Hirzebruch surface `𝔽_k` with its toric boundary is root-free (contains no internal
`(-2)`-curves). -/
theorem isRootFree_hirzebruch (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    (hirzebruch F b k hi).IsRootFree :=
  isRootFree_ofToricFan F (Fan.isRegular_hirzebruch b k hi)
    (Fan.isComplete_hirzebruch b k hi) b (Fan.hirzebruchCyclicRays b k hi)
    (Fan.hirzebruchCyclicRays_spec b k hi)

/-- The toric projective plane `ℙ²` over any separably closed perfect field has Picard rank `1`. -/
theorem finrank_picard_projectivePlane
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Module.finrank ℤ (Additive (LineBundleClass (projectivePlane F b hi).surface)) = 1 :=
  finrank_picard_ofToricFan F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi)

/-- The coordinate triangle on `ℙ²` has self-intersection `D² = 9`. -/
theorem classIntersectionNumber_boundary_self_projectivePlane
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    Chow.classIntersectionNumber F (projectivePlane F b hi).surface
      (projectivePlane F b hi).boundaryLineBundleClass
      (projectivePlane F b hi).boundaryLineBundleClass = 9 := by
  rw [← (projectivePlane F b hi).classIntersectionNumber_canonical_self]
  exact Fan.projectivePlane_classIntersectionNumber_canonical_self F b hi

/-- Every Hirzebruch surface `𝔽_k` over any separably closed perfect field has Picard rank `2`. -/
theorem finrank_picard_hirzebruch
    (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    Module.finrank ℤ (Additive (LineBundleClass (hirzebruch F b k hi).surface)) = 2 :=
  finrank_picard_ofToricFan F (Fan.isRegular_hirzebruch b k hi)
    (Fan.isComplete_hirzebruch b k hi) b (Fan.hirzebruchCyclicRays b k hi)
    (Fan.hirzebruchCyclicRays_spec b k hi)

/-- The toric boundary on every Hirzebruch surface `𝔽_k` has self-intersection `D² = 8`. -/
theorem classIntersectionNumber_boundary_self_hirzebruch
    (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    Chow.classIntersectionNumber F (hirzebruch F b k hi).surface
      (hirzebruch F b k hi).boundaryLineBundleClass
      (hirzebruch F b k hi).boundaryLineBundleClass = 8 := by
  rw [← (hirzebruch F b k hi).classIntersectionNumber_canonical_self]
  exact Fan.hirzebruch_classIntersectionNumber_canonical_self F b k hi

/-- The coordinate triangle on `ℙ²` has boundary complexity `0` (`e(𝔾_m²) = 0`). -/
theorem hasBoundaryComplexity_projectivePlane
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    (projectivePlane F b hi).boundaryIdeal.HasBoundaryComplexity 0 :=
  hasBoundaryComplexity_ofToricFan F (Fan.isRegular_projectiveSpace b hi)
    (Fan.isComplete_projectiveSpace b hi) b (Fan.projectivePlaneCyclicRays b hi)
    (Fan.projectivePlaneCyclicRays_spec b hi)

/-- The toric boundary on every Hirzebruch surface `𝔽_k` has boundary complexity `0`. -/
theorem hasBoundaryComplexity_hirzebruch
    (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    (hirzebruch F b k hi).boundaryIdeal.HasBoundaryComplexity 0 :=
  hasBoundaryComplexity_ofToricFan F (Fan.isRegular_hirzebruch b k hi)
    (Fan.isComplete_hirzebruch b k hi) b (Fan.hirzebruchCyclicRays b k hi)
    (Fan.hirzebruchCyclicRays_spec b k hi)

section AlgClosed

variable [IsAlgClosed F]

/-- The Picard integral lattice of `ℙ²` has signature `(1, 0, 0)`. -/
theorem signature_picardLattice_projectivePlane
    (b : Basis (Fin 2) ℤ N) (hi : IsIntegralLattice i) :
    (projectivePlane F b hi).picardLattice.signature = (1, 0, 0) := by
  rw [(projectivePlane F b hi).signature_picardLattice,
    (projectivePlane F b hi).picardLatticeCarrierEquiv.symm.finrank_eq,
    finrank_picard_projectivePlane F b hi]

/-- The Picard integral lattice of every Hirzebruch surface `𝔽_k` has signature `(1, 0, 1)`. -/
theorem signature_picardLattice_hirzebruch
    (b : Basis (Fin 2) ℤ N) (k : ℤ) (hi : IsIntegralLattice i) :
    (hirzebruch F b k hi).picardLattice.signature = (1, 0, 1) := by
  rw [(hirzebruch F b k hi).signature_picardLattice,
    (hirzebruch F b k hi).picardLatticeCarrierEquiv.symm.finrank_eq,
    finrank_picard_hirzebruch F b k hi]

end AlgClosed

end QPainleve.CyclePair
