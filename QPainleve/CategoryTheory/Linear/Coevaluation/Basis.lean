/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.Coevaluation.Projective

/-! # Universal maps from a finite basis -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] [Preadditive C] {E X : C}

/-- When all endomorphisms are scalar, lifting a finite basis into a biproduct
induces a bijection on maps back to the generator. -/
theorem Linear.bijective_leftComp_biproduct_lift_basis
    {R : Type*} [CommSemiring R] [Linear R C] {ι : Type*} [Finite ι]
    [HasBiproduct (fun _ : ι ↦ E)]
    (hEnd : Function.Surjective (algebraMap R (End E))) (b : Module.Basis ι R (X ⟶ E)) :
    Function.Bijective (leftComp R E (biproduct.lift (fun i ↦ b i) :
      X ⟶ ⨁ fun _ : ι ↦ E)) := by
  let f := leftComp R E (biproduct.lift (fun i ↦ b i) : X ⟶ ⨁ fun _ : ι ↦ E)
  let s := b.constr R (biproduct.π (fun _ : ι ↦ E))
  have hs : s ∘ₗ f = LinearMap.id := by
    apply LinearMap.ext_on (span_range_biproduct_π_eq_top (ι := ι) hEnd)
    rintro _ ⟨i, rfl⟩
    simp [f, s]
  have hf : f ∘ₗ s = LinearMap.id := by
    apply b.ext
    intro i
    simp [f, s]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨s, fun x ↦ DFunLike.congr_fun hs x, fun x ↦ DFunLike.congr_fun hf x⟩

end CategoryTheory
