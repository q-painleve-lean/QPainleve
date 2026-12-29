/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Core

/-! # Essential images of functors on cores -/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

/-- Passing to the maximal subgroupoids preserves the essential image on objects. -/
@[simp] theorem mem_essImage_core_iff (F : C ⥤ D) (Y : Core D) :
    F.core.essImage Y ↔ F.essImage Y.of := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨X.of, ⟨e.hom.iso⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    exact ⟨⟨X⟩, ⟨Core.isoMk e⟩⟩

end CategoryTheory.Functor
