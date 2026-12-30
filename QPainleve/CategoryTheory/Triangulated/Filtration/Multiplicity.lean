/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Filtration.Dual.Basic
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
    (i : Fin n) {E F : C} (hE : (singleton E).triangEnvelope (T.obj i))
    (h₀ : ∀ d : ℤ, Subsingleton (M.left ⟶ F⟦d⟧))
    (h : ∀ j, j ≠ i → (singleton F).triangEnvelope.leftOrthogonal (T.obj j))

section

variable {k : Type*} [CommSemiring k] [StrongRankCondition k] [Linear k C]
    {d : ℤ} [(shiftFunctor C d).Linear k]
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E ⟶ E⟦t⟧))
    (hEnd : Function.Surjective (algebraMap k (End E)))

include hE h₀ h ho hEnd

/-- A map inducing graded bijections on the generator lets the test on the
whole object recover the selected factor as a sum of shifted generators. -/
theorem nonempty_iso_biproduct_shift_of_bijective_postcomp {r : ℕ} {f : E ⟶ F}
    [Module.Free k (M.right ⟶ F⟦d⟧)]
    (hb : ∀ t : ℤ, Function.Bijective (fun g : E ⟶ E⟦t⟧ ↦ g ≫ f⟦t⟧'))
    (hv : ∀ t : ℤ, t ≠ d → Subsingleton (M.right ⟶ F⟦t⟧))
    (hf : Module.Finite k (M.right ⟶ F⟦d⟧))
    (hd : Module.finrank k (M.right ⟶ F⟦d⟧) = r) :
    Nonempty (T.obj i ≅ ⨁ fun _ : Fin r ↦ E⟦d⟧) := by
  let e := T.dualHomLinearEquiv i hE h₀ h k hb
  have := Module.Free.of_equiv (e d).symm
  refine nonempty_iso_biproduct_shift_of_finrank_eq ho hEnd hE ?_
    (Module.Finite.equiv (e d).symm) ((e d).finrank_eq.trans hd)
  intro t ht
  have := hv t ht
  exact (e t).injective.subsingleton

end

variable {k : Type*} [Field k] [Linear k C] {d : ℤ} [(shiftFunctor C d).Linear k]
    (ho : ∀ t : ℤ, t ≠ 0 → Subsingleton (E ⟶ E⟦t⟧))
    (hEnd : Function.Surjective (algebraMap k (End E)))

include hE h₀ h ho hEnd

/-- A one-dimensional degree-zero pairing with the generator and vanishing
in all other degrees suffice to recover the selected factor. -/
theorem nonempty_iso_biproduct_shift_of_dual {r : ℕ}
    (hF : ∀ t : ℤ, t ≠ 0 → Subsingleton (E ⟶ F⟦t⟧))
    (hr : Module.finrank k (E ⟶ F) = 1)
    (hv : ∀ t : ℤ, t ≠ d → Subsingleton (M.right ⟶ F⟦t⟧))
    (hf : Module.Finite k (M.right ⟶ F⟦d⟧))
    (hd : Module.finrank k (M.right ⟶ F⟦d⟧) = r) :
    Nonempty (T.obj i ≅ ⨁ fun _ : Fin r ↦ E⟦d⟧) := by
  have := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank k (E ⟶ F) by lia)
  obtain ⟨f, hn⟩ := exists_ne (0 : E ⟶ F)
  exact T.nonempty_iso_biproduct_shift_of_bijective_postcomp i hE h₀ h ho hEnd
    (Linear.bijective_postcomp_shift_of_finrank_eq_one hEnd ho hF hr hn) hv hf hd

end DistinguishedFactors

end CategoryTheory.ComposableArrows
