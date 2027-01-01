/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Span
public import QPainleve.LinearAlgebra.TensorProduct.Subquotient.Span

/-! # Scalar extension of simultaneous filtration intervals

Tensoring need only preserve the diagonal range at the tighter bound
and the numerator inclusion. With independent lifts one can instead
check the individual nonzero rows.
-/

public section

open Function Submodule

namespace IsBaseChange

variable {ι R S M W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] {f : M →ₗ[R] W} (hf : IsBaseChange S f)
    {P : ι → ℤ → Submodule R M} {c l : ι → ℤ} [Finite ι]

include hf

/-- It suffices to preserve two inclusions over the chosen algebra.
No order assumption outside the endpoints is needed. -/
theorem toSpanSubquotient_intersectionStep_of_injective
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hr : Injective ((LinearMap.range (filtrationDiagonal P (c ⊔ l))).subtype.lTensor S))
    (hi : Injective ((intersectionStep P c).subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  rw [intersectionStep_def] at hi
  let D (A : ι → Submodule R M) :=
    Injective ((LinearMap.range (LinearMap.pi fun i ↦ (A i).mkQ)).subtype.lTensor S)
  rw [filtrationDiagonal_def] at hr
  change D (fun i ↦ P i ((c ⊔ l) i)) at hr
  rw [funext he] at hr
  refine hf.toSpanSubquotient_iInf_of_injective _ _ hr hi ?_
  intro i h k
  have e := he i
  rw [Pi.sup_apply] at e
  rcases le_total (c i) (l i) with t | t
  · rw [sup_eq_right.mpr t] at e
    exact (k (inf_eq_right.mp e.symm)).elim
  · rw [sup_eq_left.mpr t] at e
    exact (h (inf_eq_left.mp e.symm)).elim

/-- Tensoring need only preserve the individual numerator inclusions on rows
where the first endpoint is not contained in the second. -/
theorem toSpanSubquotient_intersectionStep_of_injective_rows
    (hl : Subquotient.IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))
    (hcomp : ∀ i, P i (c i) ≤ P i (l i) ∨ P i (l i) ≤ P i (c i))
    (hi : ∀ i, ¬ P i (c i) ≤ P i (l i) → Injective ((P i (c i)).subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  exact hf.toSpanSubquotient_iInf_of_injective_rows _ _
    hl hi
    (fun i h k ↦ (k ((hcomp i).resolve_left h)).elim)

/-- Only rows with nonzero intervals need flat principal parts at the first cut. -/
theorem toSpanSubquotient_intersectionStep
    (hl : Subquotient.IndependentLifts (fun i ↦ P i (c i)) (fun i ↦ P i (l i)))
    (hcomp : ∀ i, P i (c i) ≤ P i (l i) ∨ P i (l i) ≤ P i (c i))
    (hflat : ∀ i, ¬ P i (c i) ≤ P i (l i) → Module.Flat R (M ⧸ P i (c i))) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  exact hf.toSpanSubquotient_iInf _ _
    hl hflat
    (fun i h k ↦ (k ((hcomp i).resolve_left h)).elim)

end IsBaseChange
