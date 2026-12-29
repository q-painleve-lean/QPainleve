/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.Coevaluation.Family
public import QPainleve.CategoryTheory.Linear.ScalarEndomorphism
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Generator
public import TauCeti.CategoryTheory.Triangulated.Orthogonal.Adjoint
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.Retract
import Mathlib.CategoryTheory.ObjectProperty.ClosureShift

/-!
# Coevaluation against a self-orthogonal object

The coefficient object belongs to the first step of the triangulated
envelope. Thus finite sums of shifts and retracts suffice. No choice of
a trivialization of the coefficient modules enters the statement.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

variable {R : Type*} [CommSemiring R] [Linear R C] [∀ n : ℤ, (shiftFunctor C n).Linear R]
    {E X : C}

section

variable [IsIdempotentComplete C]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Surjective (algebraMap R (End E)))
    (hs : Set.Finite {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)})
    (hf : ∀ n : ℤ, Module.Finite R (X ⟶ E⟦n⟧))
    (hp : ∀ n : ℤ, Module.Projective R (X ⟶ E⟦n⟧))

include ho hEnd hs hf hp

/-- Split off all graded maps into E at once. The middle arrow induces
bijections on Hom into every object of the triangulated envelope. -/
theorem extensionProduct_leftOrthogonal_triangEnvelopeIter_zero_of_finite_projective_hom_shift :
    ((singleton E).triangEnvelope.leftOrthogonal.extensionProduct
      ((singleton E).triangEnvelopeIter 0)) X := by
  let P := singleton E
  have : (P.triangEnvelopeIter 0).IsClosedUnderFiniteProducts := by
    rw [triangEnvelopeIter_zero]
    exact IsClosedUnderFiniteProducts.mk'
  have hP (n : ℤ) : P.triangEnvelopeIter 0 (E⟦n⟧) :=
    (P.triangEnvelopeIter 0).le_shift n _ (P.le_triangEnvelopeIter 0 _ (by simp [P]))
  obtain ⟨Y, hY, f, h⟩ := (homOrthogonal_shifts ho).exists_bijective_precomp hs
    (fun _ hn ↦ not_nontrivial_iff_subsingleton.mp hn)
    (fun i _ ↦ (shiftFunctor C i).surjective_algebraMap_end hEnd)
    (fun i _ ↦ hf i) (fun i _ ↦ hp i) _ (fun i _ ↦ hP i)
  obtain ⟨B, u, δ, hT⟩ := distinguished_cocone_triangle₁ f
  exact (extensionProduct_iff _ _ _).mpr ⟨B, Y, u, f, δ, hT,
    (leftOrthogonal_obj₁_iff_bijective_precomp hT E).mpr h, hY⟩

/-- The left adjoint to the inclusion of the envelope is defined at X. -/
theorem leftAdjointObjIsDefined_of_finite_projective_hom_shift :
    (singleton E).triangEnvelope.ι.leftAdjointObjIsDefined X := by
  rw [leftAdjointObjIsDefined_ι_eq]
  exact monotone_extensionProduct_right _ ((singleton E).triangEnvelopeIter_le_triangEnvelope 0)
    X (extensionProduct_leftOrthogonal_triangEnvelopeIter_zero_of_finite_projective_hom_shift
      ho hEnd hs hf hp)

end

end CategoryTheory
