/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
import TauCeti.CategoryTheory.Sites.Grothendieck

/-! # Simultaneous local lifts of presheaf sections -/

public section

open CategoryTheory Opposite

universe u v z

/-- A finite family of sections lifts along a locally surjective presheaf map
on a single covering sieve. -/
theorem CategoryTheory.Presheaf.exists_covering_lifts {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) {A : Type*} [Category* A]
    {FA : A → A → Type*} {CA : A → Type z} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory.{z} A FA] {P Q : Cᵒᵖ ⥤ A}
    (p : P ⟶ Q) [Presheaf.IsLocallySurjective J p]
    {U : C} {ι : Type*} [Finite ι] (y : ι → ToType (Q.obj (op U))) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ x : ι → ToType (P.obj (op V)),
      ∀ i, p.app _ (x i) = Q.map f.op (y i) := by
  let S (i : ι) := Presheaf.imageSieve p (y i)
  refine ⟨⨅ i, S i, J.iInf_mem (fun i ↦ Presheaf.imageSieve_mem J p (y i)), ?_⟩
  intro V f hf
  have h (i : ι) : S i f := iInf_le S i _ hf
  choose c hc using fun i ↦ (Presheaf.imageSieve_apply p (y i) V f).mp (h i)
  exact ⟨c, hc⟩
