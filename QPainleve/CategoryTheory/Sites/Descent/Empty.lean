/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # Prestack descent for the empty cover -/

public section

open CategoryTheory Opposite Bicategory

universe u v w t

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, t}) {S : C}

/-- Over an object covered by the empty family, prestack descent
makes every morphism set a singleton. -/
theorem nonempty_unique_hom_of_isPrestackFor_bot (h : F.IsPrestackFor (⊥ : Presieve S))
    (M N : F.obj (.mk (op S))) : Nonempty (Unique (M ⟶ N)) := by
  let f : ∀ i : Empty, (fun _ ↦ S) i ⟶ S := fun i ↦ i.elim
  obtain ⟨e⟩ := (F.isPrestackFor_ofArrows_iff f).mp (by rwa [Presieve.ofArrows_of_isEmpty])
  refine ⟨{ default := e.preimage ⟨fun i ↦ i.elim, by intro _ _ i; exact i.elim⟩
            uniq := fun _ ↦ e.map_injective (DescentData.hom_ext fun i ↦ i.elim) }⟩

end CategoryTheory.Pseudofunctor
