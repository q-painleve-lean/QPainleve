/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Multiplicity
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Biproduct

/-! # The multiplicity of a filtered coefficient -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.ObjectProperty

universe u w

namespace CategoryTheory.ComposableArrows.DistinguishedFactors

variable {C : Type*} [Category.{u} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {k : Type u} [Field k] [Linear k C] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    {n : ℕ} {M : ComposableArrows C n} (T : M.DistinguishedFactors) (i : Fin n)
    {E F : C} (h₀ : ∀ t : ℤ, Subsingleton (M.left ⟶ F⟦t⟧))
    (h : ∀ l, l ≠ i → (singleton F).triangEnvelope.leftOrthogonal (T.obj l))

include h₀ h in
/-- A test vanishing on the initial object and on the other factors gives
the same concentration and rank on the selected factor and the final object. -/
theorem singleDegreeProperty_coevaluationCoefficients_iff_factor (d j : ℤ) (r : ℕ) :
    singleDegreeProperty k j r ((coevaluationCoefficients k F d).obj M.right) ↔
      singleDegreeProperty k j r ((coevaluationCoefficients k F d).obj (T.obj i)) := by
  let e (t : ℤ) := T.homLinearEquiv i (leftOrthogonal_of_subsingleton h₀) h k
    ((singleton F).triangEnvelope.le_shift t F ((singleton F).le_triangEnvelope _ (by simp)))
  rw [singleDegreeProperty_coevaluationCoefficients_iff,
    singleDegreeProperty_coevaluationCoefficients_iff, Module.Finite.equiv_iff (e (d - j)),
    (e (d - j)).finrank_eq]
  exact and_congr_left' (forall_congr' fun t ↦
    imp_congr_right fun _ ↦ (e t).toEquiv.subsingleton_congr.symm)

include h₀ h in
/-- When the test pairs with the selected exceptional generator in one dimension
in degree zero, the coefficient of the entire object determines the isomorphism
type of that factor. This includes multiplicity zero. -/
theorem singleDegreeProperty_iff_nonempty_iso_biproduct_shift
    (hE : (singleton E).triangEnvelope (T.obj i))
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E ⟶ E⟦t⟧))
    (he : Function.Surjective (algebraMap k (End E)))
    (hp : HasHomInDegreeZero k E F 1)
    (d j : ℤ) [(shiftFunctor C (d - j)).Linear k] (r : ℕ) :
    singleDegreeProperty k j r ((coevaluationCoefficients k F d).obj M.right) ↔
      Nonempty (T.obj i ≅ ⨁ fun _ : Fin r ↦ E⟦d - j⟧) := by
  constructor
  · rw [singleDegreeProperty_coevaluationCoefficients_iff]
    rintro ⟨hv, hf, hr⟩
    exact T.nonempty_iso_biproduct_shift_of_dual i hE h₀ h ho he hp.vanishing hp.finrank hv hf hr
  · rintro ⟨e⟩
    apply (T.singleDegreeProperty_coevaluationCoefficients_iff_factor i h₀ h d j r).mpr
    simpa only [mul_one] using
      hp.singleDegreeProperty_coevaluationCoefficients_of_iso_biproduct_shift
        d j e

end CategoryTheory.ComposableArrows.DistinguishedFactors
