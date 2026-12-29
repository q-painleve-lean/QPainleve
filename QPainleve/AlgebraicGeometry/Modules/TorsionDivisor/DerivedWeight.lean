/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Derived
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived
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

open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Coherent

theorem mem_DCohBounded_of_homologyIn_coherentTorsion {X : Scheme.{u}} [IrreducibleSpace X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : homologyIn (coherentTorsion X) K) (hb : TStructure.t.bounded K) :
    DCohBounded X K := by
  refine DCohBounded.mem_iff.mpr ⟨DCoh.mem_iff.mpr fun i ↦ ?_, hb⟩
  exact coherentTorsion_le_isFinitePresentation X _ ((homologyIn_iff K).mp hK i)

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (H : LineBundleClass X) (d : ℤ)

/-- Intersection degree plus `d` times the length Euler characteristic,
evaluated on the alternating classes of a bounded torsion complex. -/
def derivedWeightedEulerChar (K : DerivedCategory X.Modules) : ℤ :=
  classIntersectionNumber k X H (derivedTorsionClass K).toMul + d * derivedLengthEulerChar k K

theorem derivedWeightedEulerChar_eq_of_iso {L : DerivedCategory X.Modules} (e : K ≅ L)
    (hK : homologyIn (coherentTorsion X) K) :
    derivedWeightedEulerChar k H d K = derivedWeightedEulerChar k H d L := by
  rw [derivedWeightedEulerChar, derivedWeightedEulerChar,
    derivedTorsionClass_eq_of_iso e hK, derivedLengthEulerChar_eq_of_iso k e]

theorem derivedWeightedEulerChar_eq_of_derivedTorsionClass_eq_zero
    (h : derivedTorsionClass K = 0) :
    derivedWeightedEulerChar k H d K = d * derivedLengthEulerChar k K := by
  rw [derivedWeightedEulerChar, h, toMul_zero, classIntersectionNumber_one_right, zero_add]

theorem derivedWeightedEulerChar_singleFunctor_zero {M : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    derivedWeightedEulerChar k H d ((singleFunctor X.Modules 0).obj M) =
      weightedEulerChar k H d M hM := by
  simp [derivedWeightedEulerChar, derivedTorsionClass_singleFunctor 0 hM, weightedEulerChar_def]

variable [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 2)

include hX in
theorem derivedWeightedEulerChar_of_distTriang {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : homologyIn (coherentTorsion X) T.obj₁)
    (h₃ : homologyIn (coherentTorsion X) T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    derivedWeightedEulerChar k H d T.obj₂ =
      derivedWeightedEulerChar k H d T.obj₁ + derivedWeightedEulerChar k H d T.obj₃ := by
  have he := derivedLengthEulerChar_of_distTriang k hT
    (mem_DCohBounded_of_homologyIn_coherentTorsion h₁ b₁)
    (mem_DCohBounded_of_homologyIn_coherentTorsion h₃ b₃)
  simp only [derivedWeightedEulerChar, derivedTorsionClass_of_distTriang hT h₁ h₃ b₁ b₃,
    toMul_add, classIntersectionNumber_mul_right k hX, he, mul_add]
  abel

include hX in
theorem derivedWeightedEulerChar_singleFunctor_neg_one {M : X.Modules}
    [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    derivedWeightedEulerChar k H d ((singleFunctor X.Modules (-1)).obj M) =
      -weightedEulerChar k H d M hM := by
  simp [derivedWeightedEulerChar, derivedTorsionClass_singleFunctor (-1) hM, weightedEulerChar_def,
    classIntersectionNumber_inv_right k hX, add_comm]

end AlgebraicGeometry.Scheme.Modules
