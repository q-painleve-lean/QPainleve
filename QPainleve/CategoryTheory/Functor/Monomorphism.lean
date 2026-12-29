/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
import TauCeti.CategoryTheory.Functor.EpiMono

/-! # Testing subobjects across an equivalence -/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- To check an isomorphism-invariant condition on the domains of all
monomorphisms into an object, it suffices to check it across an equivalence. -/
theorem forall_mono_iff_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] (X : C)
    (P : D → Prop) (hP : ∀ ⦃A B : D⦄, (A ≅ B) → P A → P B) :
    (∀ ⦃Y : C⦄ (i : Y ⟶ X), Mono i → P (F.obj Y)) ↔
      ∀ ⦃Z : D⦄ (j : Z ⟶ F.obj X), Mono j → P Z := by
  refine ⟨fun h Z j hj ↦ ?_, fun h Y i hi ↦ h (F.map i) inferInstance⟩
  obtain ⟨Y, i, hi, e, -⟩ := F.exists_mono_of_mem_essImage j (EssSurj.mem_essImage F Z)
  exact hP e (h i hi)

end CategoryTheory.Functor
