/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Stability

/-! # Index stability using perfect gluing fibres -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open LinearMap Submodule

universe u v₁ v₂

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J R : Type*} [Category* J] [DivisionRing R]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v₂} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} R)} [P.ι.PreservesMonomorphisms]
    (Y : P.FullSubcategory)

local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g)

variable (hq : ∀ i, Function.Injective (Y.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, Y.obj.map f = Y.obj.map (p i) ≫ Y.obj.map g)

open TauCeti.DerivedDeRham

include hq hp in
/-- It suffices to realize the numerical character on the open weight interval
by perfect gluing fibres. Intersection subobjects in the interval supply the
necessary kernel bounds even when other subobjects are not saturated. -/
theorem isIndexStable_iff_of_perfect_gluingFiber
    (h : Y.HasVertexIntersections w) {B : Type*} [Preorder B] [Zero B]
    (r : P.FullSubcategory → B) (d : B) (χ : P.FullSubcategory → ℤ)
    (hr : ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f →
      r A ∈ Set.Ioo 0 d → range (f.hom.app w).hom ≠ ⊤)
    (hl : ∀ S : Y.obj.invariantSubmodules w, S.val ≠ ⊥ → S.val ≠ ⊤ →
      r (Subobject.underlying.obj (Y.invariantVertexEmbedding w h S)) ∈ Set.Ioo 0 d)
    (hχ : ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f → r A ∈ Set.Ioo 0 d →
      ∃ U, A.obj.IsGluingFiber p U ∧ IsPerfect R U ∧ χ A = homologyEulerChar U) :
    IsIndexStable (Loops Y.obj w) (Steps Y.obj p) ↔
      ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f → r A ∈ Set.Ioo 0 d → χ A ≤ 0 := by
  refine Y.isIndexStable_iff_forall_mono_weight_mem_Ioo p hq hp h r d χ hr hl ?_ ?_ ?_
  · intro S h₀ h₁
    let T := Y.invariantVertexEmbedding w h S
    obtain ⟨_, hG, hU, -⟩ := hχ T.arrow inferInstance (hl S h₀ h₁)
    exact (hG.isPerfect_iff.mp hU).1
  · intro A f hf hw
    obtain ⟨_, hG, hU, -⟩ := hχ f hf hw
    exact (hG.isPerfect_iff.mp hU).2
  · intro A f hf hw
    obtain ⟨U, hG, -, hu⟩ := hχ f hf hw
    exact ⟨U, hG, hu⟩

end CategoryTheory.ObjectProperty.FullSubcategory
