/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.CommSq
import TauCeti.CategoryTheory.Abelian.CommSq.Basic

/-! # When an abelian pullback is also a pushout -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] [Abelian C] {A B D E Q : C}
    {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}

/-- An abelian pullback is a pushout exactly when its right edge
covers the cokernel of the bottom edge. -/
theorem isPushout_iff_epi_comp (sq : IsPullback t l r b)
    (q : E ⟶ Q) (w : b ≫ q = 0) (hq : IsColimit (CokernelCofork.ofπ q w)) :
    IsPushout t l r b ↔ Epi (r ≫ q) := by
  constructor
  · intro h
    have : Epi q := Cofork.IsColimit.epi hq
    refine ⟨fun {Z} f g e ↦ (cancel_epi q).mp (h.hom_ext ?_ ?_)⟩
    · simpa only [Category.assoc] using e
    · rw [← Category.assoc, ← Category.assoc, w, zero_comp, zero_comp]
  · intro he
    have hd : Epi sq.toCommSq.shortComplex.g := by
      refine Preadditive.epi_of_cancel_zero (biprod.desc r b) fun {Z} f hf ↦ ?_
      have hr : r ≫ f = 0 := by simpa using biprod.inl ≫= hf
      have hb : b ≫ f = 0 := by simpa using biprod.inr ≫= hf
      obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hq f hb
      change q ≫ g = f at hg
      rw [← hg, show g = 0 by
        rw [← cancel_epi (r ≫ q), Category.assoc, hg, hr, comp_zero], comp_zero]
    exact IsPushout.of_exact_shortComplex sq.toCommSq
      ((ShortComplex.exact_iff_of_iso sq.toCommSq.shortComplexIsoShortComplex').mpr
        sq.exact_shortComplex')

/-- A kernel presentation of the bottom edge gives the pushout
criterion directly, without choosing a separate cokernel. -/
theorem isPushout_iff_epi_of_kernel (sq : IsPullback t l r b)
    (q : E ⟶ Q) [Epi q] (w : b ≫ q = 0) (h : IsLimit (KernelFork.ofι b w)) :
    IsPushout t l r b ↔ Epi (r ≫ q) :=
  sq.isPushout_iff_epi_comp q w (Abelian.epiIsCokernelOfKernel _ h)

end CategoryTheory.IsPullback
