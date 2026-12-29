/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Noetherian
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Derived
public import QPainleve.AlgebraicGeometry.Modules.CoherentTorsion.Derived
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Basic
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.WeightedEuler

/-!
# Weighted Euler characteristic of a torsion complex

The two numerical invariants enter with different coefficients. Additivity of
the intersection number in the second variable gives an additive weight for
any polarization class and any integer coefficient, including on the walls.
-/

public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (H : LineBundleClass X) (d : ℤ)

section

variable [IsNoetherian X]

/-- Intersection degree plus `d` times the length Euler characteristic,
evaluated on the alternating classes of a bounded torsion complex. -/
def derivedWeightedEulerChar (K : DerivedCategory X.Modules) : ℤ :=
  classIntersectionNumber k X H (derivedTorsionClass K).toMul + d * derivedLengthEulerChar k K

/-- Separate the intersection and Euler terms of the derived weight. -/
theorem derivedWeightedEulerChar_def (K : DerivedCategory X.Modules) :
    derivedWeightedEulerChar k H d K =
      classIntersectionNumber k X H (derivedTorsionClass K).toMul +
        d * derivedLengthEulerChar k K := by rfl

theorem derivedWeightedEulerChar_eq_of_iso {L : DerivedCategory X.Modules} (e : K ≅ L) :
    derivedWeightedEulerChar k H d K = derivedWeightedEulerChar k H d L := by
  rw [derivedWeightedEulerChar, derivedWeightedEulerChar,
    derivedTorsionClass_eq_of_iso e, derivedLengthEulerChar_eq_of_iso k e]

theorem derivedWeightedEulerChar_eq_of_derivedTorsionClass_eq_zero
    (h : derivedTorsionClass K = 0) :
    derivedWeightedEulerChar k H d K = d * derivedLengthEulerChar k K := by
  rw [derivedWeightedEulerChar, h, toMul_zero, classIntersectionNumber_one_right, zero_add]

@[simp] theorem derivedWeightedEulerChar_eq_zero_of_isZero (hK : IsZero K) :
    derivedWeightedEulerChar k H d K = 0 :=
  by
    rw [derivedWeightedEulerChar_eq_of_derivedTorsionClass_eq_zero k H d
      (derivedTorsionClass_eq_zero_of_isZero hK), derivedLengthEulerChar_eq_zero_of_isZero k hK,
      mul_zero]

@[simp] theorem derivedWeightedEulerChar_singleFunctor_zero {M : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    derivedWeightedEulerChar k H d ((singleFunctor X.Modules 0).obj M) =
      weightedEulerChar k H d M hM := by
  simp [derivedWeightedEulerChar, derivedTorsionClass_singleFunctor 0 hM, weightedEulerChar_def]

end

variable [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 2)

include hX in
@[simp] theorem derivedWeightedEulerChar_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    derivedWeightedEulerChar k H d (K⟦n⟧) =
      (n.negOnePow : ℤ) • derivedWeightedEulerChar k H d K := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [derivedWeightedEulerChar, derivedTorsionClass_shift, toMul_zsmul,
    classIntersectionNumber_zpow_right k hX, derivedLengthEulerChar_shift,
    derivedWeightedEulerChar, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, mul_add, mul_left_comm d]

include hX in
theorem derivedWeightedEulerChar_eq_add_of_distTriang {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : homologyIn (coherentTorsion X) T.obj₁)
    (h₃ : homologyIn (coherentTorsion X) T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    derivedWeightedEulerChar k H d T.obj₂ =
      derivedWeightedEulerChar k H d T.obj₁ + derivedWeightedEulerChar k H d T.obj₃ := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have he := derivedLengthEulerChar_eq_add_of_distTriang k hT
    (mem_DCohBounded_of_homologyIn_coherentTorsion h₁ b₁)
    (mem_DCohBounded_of_homologyIn_coherentTorsion h₃ b₃)
  simp only [derivedWeightedEulerChar, derivedTorsionClass_eq_add_of_distTriang hT h₁ h₃ b₁ b₃,
    toMul_add, classIntersectionNumber_mul_right k hX, he, mul_add]
  abel

include hX in
/-- A sheaf in degree `i` contributes its weight with the cohomological sign. -/
@[simp] theorem derivedWeightedEulerChar_singleFunctor (i : ℤ) {M : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    derivedWeightedEulerChar k H d ((singleFunctor X.Modules i).obj M) =
      (i.negOnePow : ℤ) • weightedEulerChar k H d M hM := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let e := ((singleFunctors X.Modules).shiftIso (-i) i 0 (by lia)).app M
  rw [← derivedWeightedEulerChar_eq_of_iso k H d e, Functor.comp_obj,
    derivedWeightedEulerChar_shift k H d hX, derivedWeightedEulerChar_singleFunctor_zero k H d hM,
    Int.negOnePow_neg]

end AlgebraicGeometry.Scheme.Modules
