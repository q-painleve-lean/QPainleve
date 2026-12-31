/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! # Lifting sections along a family of arrows -/

public section

open Opposite

universe v

namespace CategoryTheory.Presheaf

/-- An arrow belongs to the image sieve if the section lifts after restriction
along each member of a family, provided source sections can realize any family
of restrictions and target sections are determined by their restrictions. -/
theorem imageSieve_of_comp {C : Type*} [Category* C] {F G : Cᵒᵖ ⥤ Type v}
    (p : F ⟶ G) {X Y : C} (y : G.obj (op X)) (g : Y ⟶ X)
    {ι : Sort*} {Z : ι → C} (π : ∀ i, Z i ⟶ Y)
    (hF : Function.Surjective (fun (x : F.obj (op Y)) i ↦ F.map (π i).op x))
    (hG : Function.Injective (fun (x : G.obj (op Y)) i ↦ G.map (π i).op x))
    (hx : ∀ i, imageSieve p y (π i ≫ g)) : imageSieve p y g := by
  simp only [imageSieve_apply] at hx
  choose z hz using hx
  obtain ⟨x, he⟩ := hF z
  refine ⟨x, hG ?_⟩
  funext i
  change G.map (π i).op (p.app _ x) = G.map (π i).op (G.map g.op y)
  rw [← NatTrans.naturality_apply, ← G.map_comp_apply]
  exact (congrArg (p.app (op (Z i))) (congrFun he i)).trans (hz i)

end CategoryTheory.Presheaf
