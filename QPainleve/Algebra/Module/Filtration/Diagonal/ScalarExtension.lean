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

A flat diagonal cokernel at the pointwise maximum of two cuts
suffices when the numerator remains embedded. With surjectivity
at that cut one can instead check individual rows.
The two cuts need not be comparable.
-/

public section

open Function Submodule

namespace IsBaseChange

variable {ι R S M W : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup W] [Module R W] [Module S W]
    [IsScalarTower R S W] {f : M →ₗ[R] W} (hf : IsBaseChange S f)
    {P : ι → ℤ → Submodule R M} {c l : ι → ℤ} [Finite ι]

omit [Finite ι] [Algebra R S] [IsScalarTower R S W] in
private theorem span_image_inf_of_cut_sup
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i)) (i : ι) :
    span S (f '' P i (c i)) ⊓ span S (f '' P i (l i)) =
      span S (f '' (P i (c i) ⊓ P i (l i) : Submodule R M)) := by
  rw [← he]
  rcases le_total (c i) (l i) with h | h
  · have hi := he i
    rw [Pi.sup_apply, sup_eq_right.mpr h] at hi ⊢
    exact inf_eq_right.mpr (span_mono (Set.image_mono
      (show P i (l i) ≤ P i (c i) from inf_eq_right.mp hi.symm)))
  · have hi := he i
    rw [Pi.sup_apply, sup_eq_left.mpr h] at hi ⊢
    exact inf_eq_left.mpr (span_mono (Set.image_mono
      (show P i (c i) ≤ P i (l i) from inf_eq_left.mp hi.symm)))

omit [Finite ι] in
private theorem surjective_of_cut_sup
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l))) :
    Surjective (LinearMap.pi fun i ↦ (P i (c i) ⊓ P i (l i)).mkQ) := by
  rw [filtrationDiagonal_def] at hs
  exact Subquotient.surjective_pi_mkQ_of_le _ (fun i ↦ P i ((c ⊔ l) i)) (fun i ↦ (he i).le) hs

include hf

/-- For crossing cuts, a flat diagonal cokernel at the tighter bound suffices.
No order assumption outside those endpoints is needed. -/
theorem toSpanSubquotient_intersectionStep_of_injective
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    [hk : Module.Flat R ((∀ i, M ⧸ P i ((c ⊔ l) i)) ⧸
      LinearMap.range (filtrationDiagonal P (c ⊔ l)))]
    (hi : Injective ((intersectionStep P c).subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  rw [intersectionStep_def] at hi
  let D (A : ι → Submodule R M) :=
    Module.Flat R ((∀ i, M ⧸ A i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (A i).mkQ))
  rw [filtrationDiagonal_def] at hk
  change D (fun i ↦ P i ((c ⊔ l) i)) at hk
  rw [funext he] at hk
  unfold D at hk
  exact hf.toSpanSubquotient_iInf_of_injective _ _ hi (span_image_inf_of_cut_sup he)

/-- Tensoring need only preserve the individual numerator inclusions on rows
where the first endpoint is not contained in the second. -/
theorem toSpanSubquotient_intersectionStep_of_injective_rows
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l)))
    (hi : ∀ i, ¬ P i (c i) ≤ P i (l i) → Injective ((P i (c i)).subtype.lTensor S)) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  exact hf.toSpanSubquotient_iInf_of_injective_rows _ _
    (Subquotient.independentLifts_of_surjective_pi_mkQ_inf _ _ (surjective_of_cut_sup he hs))
    hi
    (span_image_inf_of_cut_sup he)

/-- Only rows with nonzero intervals need flat principal parts at the first cut. -/
theorem toSpanSubquotient_intersectionStep
    (he : ∀ i, P i ((c ⊔ l) i) = P i (c i) ⊓ P i (l i))
    (hs : Surjective (filtrationDiagonal P (c ⊔ l)))
    (hflat : ∀ i, ¬ P i (c i) ≤ P i (l i) → Module.Flat R (M ⧸ P i (c i))) :
    IsBaseChange S (toSpanSubquotient S f (intersectionStep P c) (intersectionStep P l)) := by
  rw [intersectionStep_def, intersectionStep_def]
  exact hf.toSpanSubquotient_iInf _ _
    (Subquotient.independentLifts_of_surjective_pi_mkQ_inf _ _ (surjective_of_cut_sup he hs))
    hflat (span_image_inf_of_cut_sup he)

end IsBaseChange
