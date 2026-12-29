/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Dual
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Basis
import QPainleve.CategoryTheory.Linear.ScalarEndomorphism

/-! # Recovering the rank and degree of a filtered coefficient -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory.ComposableArrows

variable {C : Type*} [Category* C] {n : ℕ} {M : ComposableArrows C n}
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [HasZeroObject C] [Pretriangulated C]

namespace DistinguishedFactors

variable (T : M.DistinguishedFactors)
    {E : Fin n → C} (hE : ∀ j, (singleton (E j)).triangEnvelope (T.obj j))
    (i : Fin n) {F : C}
    (h₀ : ∀ d : ℤ, Subsingleton (M.left ⟶ F⟦d⟧))
    (h : ∀ j, j ≠ i → ∀ d : ℤ, Subsingleton (E j ⟶ F⟦d⟧))

variable {k : Type*} [Field k] [Linear k C] {d : ℤ} [(shiftFunctor C d).Linear k]
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E i ⟶ (E i)⟦t⟧))
    (hEnd : Function.Surjective (algebraMap k (End (E i))))
    (hF : ∀ t : ℤ, t ≠ 0 → Subsingleton (E i ⟶ F⟦t⟧))
    (hr : Module.finrank k (E i ⟶ F) = 1)

include hE h₀ h ho hEnd hF hr

/-- If the graded test of the entire object is concentrated in degree
`d` with dimension `r`, the selected factor is a sum of `r` copies of
the corresponding generator shifted by `d`. The test object is only
required to be dual to the generators, and the factor may initially
belong to any stage of the thick envelope. -/
theorem nonempty_iso_biproduct_shift_of_dual {r : ℕ}
    (hv : ∀ t : ℤ, t ≠ d → Subsingleton (M.right ⟶ F⟦t⟧))
    (hf : Module.Finite k (M.right ⟶ F⟦d⟧))
    (hd : Module.finrank k (M.right ⟶ F⟦d⟧) = r) :
    Nonempty (T.obj i ≅ ⨁ fun _ : Fin r ↦ (E i)⟦d⟧) := by
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (E i ⟶ F) by lia)
  obtain ⟨f, hn⟩ := exists_ne (0 : E i ⟶ F)
  let e := T.dualHomLinearEquiv hE i h₀ h k
    (Linear.bijective_postcomp_shift_of_finrank_eq_one hEnd ho hF hr hn)
  refine nonempty_iso_biproduct_shift_of_finrank_eq ho hEnd (hE i) ?_
    (Module.Finite.equiv (e d).symm) ((e d).finrank_eq.trans hd)
  intro t ht
  have := hv t ht
  exact (e t).injective.subsingleton

end DistinguishedFactors

end CategoryTheory.ComposableArrows
