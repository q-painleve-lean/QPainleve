/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Homology.EulerSum
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Length Euler characteristics of bounded coherent complexes

Take the alternating sum of the length Euler characteristics of the cohomology
sheaves. Over a field, properness gives the finiteness needed to prove additivity
on triangles in the bounded coherent derived category.
-/

public noncomputable section

universe w u

open CategoryTheory Limits Pretriangulated DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K L : DerivedCategory X.Modules}

section Length

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- Alternating length Euler characteristic of the cohomology sheaves.
For infinitely many nonzero terms the `finsum` convention gives zero. -/
def derivedLengthEulerChar (K : DerivedCategory X.Modules) : ℤ :=
  homologyEulerSum (lengthEulerChar R) K

/-- Compute the derived Euler characteristic from the sheaf invariant. -/
theorem derivedLengthEulerChar_def (K : DerivedCategory X.Modules) :
    derivedLengthEulerChar R K = homologyEulerSum (lengthEulerChar R) K := by rfl

@[simp] theorem derivedLengthEulerChar_eq_zero_of_isZero (hK : IsZero K) :
    derivedLengthEulerChar R K = 0 :=
  homologyEulerSum_eq_zero_of_isZero (lengthEulerChar_eq_zero_of_isZero R) hK

theorem derivedLengthEulerChar_eq_of_iso (e : K ≅ L) :
    derivedLengthEulerChar R K = derivedLengthEulerChar R L :=
  homologyEulerSum_eq_of_iso (P := ⊤) (fun i _ ↦ lengthEulerChar_congr R i) e
    ((homologyIn_iff K).mpr fun _ ↦ trivial)

@[simp] theorem derivedLengthEulerChar_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    derivedLengthEulerChar R (K⟦n⟧) = (n.negOnePow : ℤ) • derivedLengthEulerChar R K :=
  homologyEulerSum_shift (P := ⊤) (fun i _ ↦ lengthEulerChar_congr R i)
    ((homologyIn_iff K).mpr fun _ ↦ trivial) n

@[simp] theorem derivedLengthEulerChar_singleFunctor (i : ℤ) (M : X.Modules) :
    derivedLengthEulerChar R ((singleFunctor X.Modules i).obj M) =
      (i.negOnePow : ℤ) • lengthEulerChar R M :=
  homologyEulerSum_singleFunctor (P := ⊤) (lengthEulerChar_eq_zero_of_isZero R)
    (fun e _ ↦ lengthEulerChar_congr R e) i (M := M) trivial

theorem derivedLengthEulerChar_eq_smul_sub (K : DerivedCategory X.Modules) (n : ℤ)
    [K.IsGE (n - 1)] [K.IsLE n] :
    derivedLengthEulerChar R K = (n.negOnePow : ℤ) •
      (lengthEulerChar R ((homologyFunctor X.Modules n).obj K) -
        lengthEulerChar R ((homologyFunctor X.Modules (n - 1)).obj K)) :=
  homologyEulerSum_eq_smul_sub (lengthEulerChar_eq_zero_of_isZero R) K n

end Length

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- Additivity for triangles whose outer terms have bounded coherent cohomology. -/
theorem derivedLengthEulerChar_eq_add_of_distTriang {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (h₁ : DCohBounded X T.obj₁) (h₃ : DCohBounded X T.obj₃) :
    derivedLengthEulerChar k T.obj₂ =
      derivedLengthEulerChar k T.obj₁ + derivedLengthEulerChar k T.obj₃ := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have h₂ := (DCohBounded X).ext_of_isTriangulatedClosed₂ T hT h₁ h₃
  have aux {K : DerivedCategory X.Modules} (h : DCohBounded X K) :
      homologyIn (isFinitePresentation X) K ∧ TStructure.t.bounded K :=
    ⟨(homologyIn_iff _).mpr (DCoh.mem_iff.mp (DCohBounded.mem_iff.mp h).1),
      (DCohBounded.mem_iff.mp h).2⟩
  exact homologyEulerSum_eq_add_of_distTriang (isAdditiveOn_lengthEulerChar k) hT
    (aux h₁).1 (aux h₂).1 (aux h₃).1 (aux h₁).2 (aux h₃).2

end AlgebraicGeometry.Scheme.Modules
