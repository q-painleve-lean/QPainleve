/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.SingleDegree
public import QPainleve.CategoryTheory.Linear.HasHomInDegreeZero
import QPainleve.CategoryTheory.Linear.Shift
import TauCeti.CategoryTheory.Linear.Biproduct

/-! # Coefficients of sums of shifted objects -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u w

namespace CategoryTheory.HasHomInDegreeZero

variable {C : Type*} [Category.{u} C] [Preadditive C] [HasShift C ℤ]
    {k : Type u} [Field k] [Linear k C] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    {X E F : C} {s : ℕ}

/-- A test object pairing with a generator in degree zero with rank `s` detects
a sum of `r` shifted copies with rank `r * s` in the complementary degree.
This direction requires no hypothesis on the endomorphisms of the generator. -/
theorem singleDegreeProperty_coevaluationCoefficients_of_iso_biproduct_shift
    (h : HasHomInDegreeZero k E F s) (d i : ℤ)
    [(shiftFunctor C (d - i)).Additive] [(shiftFunctor C (d - i)).Linear k]
    {r : ℕ} [HasBiproduct (fun _ : Fin r ↦ E⟦d - i⟧)]
    (e : X ≅ ⨁ fun _ : Fin r ↦ E⟦d - i⟧) :
    singleDegreeProperty k i (r * s) ((coevaluationCoefficients k F d).obj X) := by
  rw [singleDegreeProperty_coevaluationCoefficients_iff]
  let eqv (t : ℤ) := Linear.homCongr k e (Iso.refl (F⟦t⟧))
  let a := (shiftFunctor C (d - i)).homLinearEquiv k E F
  have := h.finite
  have := Module.Finite.equiv a
  refine ⟨fun t ht ↦ ?_, Module.Finite.equiv (eqv _).symm, ?_⟩
  · have : Subsingleton (E⟦d - i⟧ ⟶ F⟦t⟧) :=
      (Linear.homShiftSourceEquiv k E F (t - (d - i)) (d - i) t
        (by lia)).toEquiv.subsingleton_congr.mp
        (h.vanishing _ (by lia))
    apply (eqv t).toEquiv.subsingleton_congr.mpr
    exact ⟨fun f g ↦ biproduct.hom_ext' f g fun _ ↦ Subsingleton.elim _ _⟩
  · have hr : Module.finrank k (E⟦d - i⟧ ⟶ F⟦d - i⟧) = s := a.finrank_eq.symm.trans h.finrank
    rw [(eqv _).finrank_eq, TauCeti.finrank_hom_biproduct]
    simp [hr]

end CategoryTheory.HasHomInDegreeZero
