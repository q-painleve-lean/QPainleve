/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed

/-! # Checking equality and closedness of sieves on a cover -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.GrothendieckTopology

variable {C : Type*} [Category* C] {J K : GrothendieckTopology C} {X : C}
    {S T U : Sieve X}

/-- Closed sieves which agree on a cover are equal. -/
theorem IsClosed.eq_of_pullback_eq (hS : J.IsClosed S) (hT : J.IsClosed T)
    (hU : U ∈ J X) (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), U f → S.pullback f = T.pullback f) :
    S = T := by
  let F := (Functor.closedSieves J).toFunctor
  have he : (⟨S, hS⟩ : F.obj (op X)) = ⟨T, hT⟩ := by
    refine ((classifier_isSheaf J).isSeparated U hU).ext fun Y f hf ↦ ?_
    exact Subtype.ext (h f hf)
  exact congrArg Subtype.val he

/-- A sieve already closed for the covering topology is closed for a finer
topology if it is so on the members of a cover. -/
theorem IsClosed.of_pullback (hS : J.IsClosed S) (hle : J ≤ K)
    (hU : U ∈ J X) (h : ∀ ⦃Y : C⦄ (f : Y ⟶ X), U f → K.IsClosed (S.pullback f)) :
    K.IsClosed S := by
  have hc : J.IsClosed (K.close S) := fun _ _ hf ↦ K.close_isClosed S _ (hle _ hf)
  rw [K.isClosed_iff_close_eq_self]
  refine hc.eq_of_pullback_eq hS hU fun Y f hf ↦ ?_
  rw [← K.pullback_close, K.close_eq_self_of_isClosed (h f hf)]

end CategoryTheory.GrothendieckTopology
