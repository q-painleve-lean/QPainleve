/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed
public import Mathlib.CategoryTheory.Sites.Subsheaf
import TauCeti.CategoryTheory.Sites.Subsheaf

/-! # Restriction and local membership of sections in a subfunctor -/

public section

open CategoryTheory Opposite

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : Cᵒᵖ ⥤ Type*} (G : Subfunctor F) {X : Cᵒᵖ} {Y : C}

/-- Restricting the section pulls back the sieve of membership. -/
@[simp] theorem pullback_sieveOfSection (x : F.obj X) (f : Y ⟶ X.unop) :
    (G.sieveOfSection x).pullback f = G.sieveOfSection (F.map f.op x) := by
  ext Z g
  simp [Sieve.pullback]

/-- Passing to local membership takes the closure of the sieve. -/
theorem sieveOfSection_sheafify (J : GrothendieckTopology C) (x : F.obj X) :
    (G.sheafify J).sieveOfSection x = J.close (G.sieveOfSection x) := by
  ext Z g
  rw [mem_sieveOfSection_iff, mem_sheafify_iff, ← pullback_sieveOfSection]
  rfl

/-- A subfunctor of a representable is determined by the sieve of its
universal section. -/
theorem sieveOfSection_id_injective (A : C) :
    Function.Injective (fun H : Subfunctor (yoneda.obj A) ↦
      H.sieveOfSection (U := op A) (𝟙 A)) := by
  intro H K h
  ext B f
  change B.unop ⟶ A at f
  have he := iff_of_eq (congrArg (fun S : Sieve A ↦ S f) h)
  change f ≫ 𝟙 A ∈ H.obj B ↔ f ≫ 𝟙 A ∈ K.obj B at he
  simpa only [Category.comp_id] using he

end CategoryTheory.Subfunctor
