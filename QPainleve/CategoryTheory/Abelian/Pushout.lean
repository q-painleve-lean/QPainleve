/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.CommSq

/-! # When a pullback along a subobject is also a pushout -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category* C] [Abelian C] {A B D E Q : C}
    {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ E} {b : D ⟶ E}

/-- A pullback along a monomorphism is a pushout exactly when the
other map covers the quotient by that monomorphism. -/
theorem isPushout_iff_epi_comp (sq : IsPullback t l r b) [Mono b]
    (q : E ⟶ Q) (w : b ≫ q = 0) (hq : IsColimit (CokernelCofork.ofπ q w)) :
    IsPushout t l r b ↔ Epi (r ≫ q) := by
  constructor
  · intro h
    have : Epi q := Cofork.IsColimit.epi hq
    refine ⟨fun {Z} f g e ↦ (cancel_epi q).mp (h.hom_ext ?_ ?_)⟩
    · simpa only [Category.assoc] using e
    · rw [← Category.assoc, ← Category.assoc, w, zero_comp, zero_comp]
  · intro he
    let d := pushout.desc r b sq.w
    have hi : pushout.inl t l ≫ d = r := pushout.inl_desc _ _ _
    have hj : pushout.inr t l ≫ d = b := pushout.inr_desc _ _ _
    have : Mono d := (IsPushout.of_hasPushout t l).flip.mono_of_isPullback_of_mono
      sq.flip d hj hi
    have : Epi d := Preadditive.epi_of_cancel_zero _ fun {Z} f hf ↦ by
      have hb : b ≫ f = 0 := by rw [← hj, Category.assoc, hf, comp_zero]
      obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' hq f hb
      change q ≫ g = f at hg
      have hz : g = 0 := by
        rw [← cancel_epi (r ≫ q), Category.assoc, hg, ← hi, Category.assoc, hf, comp_zero,
          comp_zero]
      rw [← hg, hz, comp_zero]
    have := isIso_of_mono_of_epi d
    exact IsPushout.of_iso_pushout sq.toCommSq (asIso d).symm
      (by rw [Iso.symm_hom, Iso.comp_inv_eq]; exact hi.symm)
      (by rw [Iso.symm_hom, Iso.comp_inv_eq]; exact hj.symm)

/-- A kernel presentation of the bottom edge gives the pushout
criterion directly, without choosing a separate cokernel. -/
theorem isPushout_iff_epi_of_kernel (sq : IsPullback t l r b)
    (q : E ⟶ Q) [Epi q] (w : b ≫ q = 0) (h : IsLimit (KernelFork.ofι b w)) :
    IsPushout t l r b ↔ Epi (r ≫ q) := by
  have : Mono b := Fork.IsLimit.mono h
  exact sq.isPushout_iff_epi_comp q w (Abelian.epiIsCokernelOfKernel _ h)

end CategoryTheory.IsPullback
