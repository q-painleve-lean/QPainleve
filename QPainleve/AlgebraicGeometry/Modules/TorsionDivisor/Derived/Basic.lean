/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Homology.EulerSum
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Additive
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class

/-!
# Codimension-one cycles of complexes with coherent torsion cohomology

The Weil divisor records signed stalk lengths. Its construction precedes any
local factoriality assumption. On a locally factorial integral scheme its
image in the Picard group gives the class used in the point-sheaf test.
-/

public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace DerivedCategory

section Divisor

variable {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]

variable [HasDerivedCategory.{w} X.Modules] {K L : DerivedCategory X.Modules}

/-- Alternating Weil divisor, intended for bounded complexes with coherent torsion
cohomology. The individual terms use the zero extension `torsionDivisorOrZero`. -/
def derivedTorsionDivisor (K : DerivedCategory X.Modules) : SchemeWeilDivisor X :=
  homologyEulerSum torsionDivisorOrZero K

/-- Compute the derived divisor by summing the extended sheaf cycles. -/
theorem derivedTorsionDivisor_def (K : DerivedCategory X.Modules) :
    derivedTorsionDivisor K = homologyEulerSum torsionDivisorOrZero K := by rfl

@[simp] theorem derivedTorsionDivisor_eq_zero_of_isZero (hK : IsZero K) :
    derivedTorsionDivisor K = 0 :=
  homologyEulerSum_eq_zero_of_isZero torsionDivisorOrZero_eq_zero_of_isZero hK

theorem derivedTorsionDivisor_eq_of_iso (e : K ≅ L) :
    derivedTorsionDivisor K = derivedTorsionDivisor L :=
  homologyEulerSum_eq_of_iso (P := ⊤) (fun i _ ↦ torsionDivisorOrZero_eq_of_iso i) e
    ((homologyIn_iff K).mpr fun _ ↦ trivial)

@[simp] theorem derivedTorsionDivisor_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    derivedTorsionDivisor (K⟦n⟧) = (n.negOnePow : ℤ) • derivedTorsionDivisor K :=
  homologyEulerSum_shift (P := ⊤) (fun i _ ↦ torsionDivisorOrZero_eq_of_iso i)
    ((homologyIn_iff K).mpr fun _ ↦ trivial) n

/-- The extension by zero computes the cycle of any sheaf in a single degree. -/
@[simp] theorem derivedTorsionDivisor_singleFunctor_eq_smul (i : ℤ) (M : X.Modules) :
    derivedTorsionDivisor ((singleFunctor X.Modules i).obj M) =
      (i.negOnePow : ℤ) • M.torsionDivisorOrZero :=
  homologyEulerSum_singleFunctor (P := ⊤) isAdditiveOn_torsionDivisorOrZero.eq_zero_of_isZero
    (fun e _ ↦ torsionDivisorOrZero_eq_of_iso e) i (M := M) trivial

theorem derivedTorsionDivisor_singleFunctor (i : ℤ) {M : X.Modules} [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    derivedTorsionDivisor ((singleFunctor X.Modules i).obj M) =
      (i.negOnePow : ℤ) • M.torsionDivisor hM := by
  rw [derivedTorsionDivisor_singleFunctor_eq_smul, torsionDivisorOrZero_eq hM]

theorem derivedTorsionDivisor_eq_add_of_distTriang {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : homologyIn (coherentTorsion X) T.obj₁)
    (h₃ : homologyIn (coherentTorsion X) T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    derivedTorsionDivisor T.obj₂ = derivedTorsionDivisor T.obj₁ + derivedTorsionDivisor T.obj₃ :=
  homologyEulerSum_eq_add_of_distTriang isAdditiveOn_torsionDivisorOrZero hT h₁
    ((homologyIn (coherentTorsion X)).ext_of_isTriangulatedClosed₂ T hT h₁ h₃) h₃ b₁ b₃

/-- The coefficient at a prime divisor is the alternating sum of the lengths
of all the cohomology stalks there, counted with their multiplicities. -/
theorem coeff_derivedTorsionDivisor (hK : homologyIn (coherentTorsion X) K)
    (a b : ℤ) [K.IsGE a] [K.IsLE b] (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (derivedTorsionDivisor K) p =
      ∑ i ∈ Finset.Icc a b, (i.negOnePow : ℤ) *
        (Module.length (X.presheaf.stalk p)
          (((homologyFunctor X.Modules i).obj K).presheaf.stalk p)).toNat := by
  rw [derivedTorsionDivisor, homologyEulerSum_eq_sum
    isAdditiveOn_torsionDivisorOrZero.eq_zero_of_isZero K a b,
    WeilDivisor.coeff_eq_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨_, _, hi⟩ := coherentTorsion_iff.mp ((homologyIn_iff K).mp hK i)
  rw [← WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_zsmul, torsionDivisorOrZero_eq hi,
    coeff_torsionDivisor]

end Divisor

section Class

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

/-- The class of the alternating cycle in the Picard group. -/
def derivedTorsionClass (K : DerivedCategory X.Modules) : Additive (LineBundleClass X) :=
  weilToLineBundleClassHom X (derivedTorsionDivisor K)

/-- The derived class is the image of the alternating Weil divisor. -/
theorem derivedTorsionClass_def (K : DerivedCategory X.Modules) :
    derivedTorsionClass K = weilToLineBundleClassHom X (derivedTorsionDivisor K) := by rfl

@[simp] theorem derivedTorsionClass_eq_zero_of_isZero (hK : IsZero K) :
    derivedTorsionClass K = 0 :=
  by rw [derivedTorsionClass, derivedTorsionDivisor_eq_zero_of_isZero hK, map_zero]

theorem derivedTorsionClass_eq_of_iso {L : DerivedCategory X.Modules}
    (e : K ≅ L) :
    derivedTorsionClass K = derivedTorsionClass L :=
  congrArg (weilToLineBundleClassHom X) (derivedTorsionDivisor_eq_of_iso e)

@[simp] theorem derivedTorsionClass_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    derivedTorsionClass (K⟦n⟧) = (n.negOnePow : ℤ) • derivedTorsionClass K := by
  rw [derivedTorsionClass, derivedTorsionDivisor_shift, map_zsmul, derivedTorsionClass]

@[simp] theorem derivedTorsionClass_singleFunctor_eq_zero (i : ℤ) {M : X.Modules}
    (hM : ¬ coherentTorsion X M) :
    derivedTorsionClass ((singleFunctor X.Modules i).obj M) = 0 := by
  rw [derivedTorsionClass, derivedTorsionDivisor_singleFunctor_eq_smul,
    torsionDivisorOrZero_eq_zero hM, smul_zero, map_zero]

@[simp] theorem derivedTorsionClass_singleFunctor (i : ℤ) {M : X.Modules} [M.IsQuasicoherent]
    [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport) :
    derivedTorsionClass ((singleFunctor X.Modules i).obj M) =
      (i.negOnePow : ℤ) • M.torsionClass hM := by
  rw [derivedTorsionClass, derivedTorsionDivisor_singleFunctor i hM, map_zsmul, torsionClass_def]

theorem derivedTorsionClass_eq_add_of_distTriang {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : homologyIn (coherentTorsion X) T.obj₁)
    (h₃ : homologyIn (coherentTorsion X) T.obj₃)
    (b₁ : TStructure.t.bounded T.obj₁) (b₃ : TStructure.t.bounded T.obj₃) :
    derivedTorsionClass T.obj₂ = derivedTorsionClass T.obj₁ + derivedTorsionClass T.obj₃ := by
  simp only [derivedTorsionClass,
    derivedTorsionDivisor_eq_add_of_distTriang hT h₁ h₃ b₁ b₃, map_add]

variable (n : ℤ) [K.IsGE (n - 1)] [K.IsLE n]
    [((homologyFunctor X.Modules n).obj K).IsQuasicoherent]
    [((homologyFunctor X.Modules n).obj K).IsFiniteType]
    [((homologyFunctor X.Modules (n - 1)).obj K).IsQuasicoherent]
    [((homologyFunctor X.Modules (n - 1)).obj K).IsFiniteType]
    (hM : genericPoint X ∉ ((homologyFunctor X.Modules n).obj K).stalkSupport)
    (hF : genericPoint X ∉ ((homologyFunctor X.Modules (n - 1)).obj K).stalkSupport)

theorem derivedTorsionClass_eq_smul_sub :
    derivedTorsionClass K = (n.negOnePow : ℤ) •
      (((homologyFunctor X.Modules n).obj K).torsionClass hM -
        ((homologyFunctor X.Modules (n - 1)).obj K).torsionClass hF) := by
  rw [derivedTorsionClass, derivedTorsionDivisor,
    homologyEulerSum_eq_smul_sub torsionDivisorOrZero_eq_zero_of_isZero K n, map_zsmul, map_sub,
    torsionDivisorOrZero_eq hM, torsionDivisorOrZero_eq hF, torsionClass_def, torsionClass_def]

end Class

end DerivedCategory
