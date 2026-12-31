/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
import QPainleve.CategoryTheory.Sites.Descent.Disjoint
import TauCeti.CategoryTheory.Sites.Descent.Disjoint
import TauCeti.CategoryTheory.Sites.Descent.DescentData

/-! # Isomorphism classes over disjoint covers

The fibres need not be thin on the pieces themselves. On the diagonal
overlaps the transitions are identities. On the other overlaps we use
uniqueness of morphisms, as holds by descent for the empty family.
-/

public section

open CategoryTheory Opposite Bicategory

universe u v w t

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, t})
    {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable [∀ i, Mono (f i)]
    (hd : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Nonempty (Unique (M ⟶ N)))

/-- Local isomorphisms of two objects glue over monomorphisms when all
off-diagonal overlaps have thin fibres. -/
theorem injective_pi_moduliFunctor_map_of_disjoint
    (hs : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Subsingleton (M ⟶ N))
    (h : F.IsPrestackFor (Presieve.ofArrows X f)) :
    Function.Injective fun (x : F.moduliFunctor.obj (op S)) i ↦ F.moduliFunctor.map (f i).op x := by
  intro x y he
  obtain ⟨M, rfl⟩ := F.moduliClass_surjective _ x
  obtain ⟨N, rfl⟩ := F.moduliClass_surjective _ y
  obtain ⟨ht⟩ := (F.isPrestackFor_ofArrows_iff f).mp h
  let T := F.toDescentData f
  have e (i : ι) : Nonempty ((T.obj M).obj i ≅ (T.obj N).obj i) := by
    have hi := congrFun he i
    simp only [moduliFunctor_map_moduliClass] at hi
    exact F.moduliClass_eq_iff.mp hi
  exact F.moduliClass_eq_iff.mpr ⟨ht.preimageIso
    (DescentData.isoMk (fun i ↦ (e i).some)
      (by simpa only [DescentData.homOfDisjoint_hom] using
        (DescentData.homOfDisjoint hs (fun i ↦ (e i).some.hom)).comm))⟩

include hd in
/-- Effective descent over a disjoint family of monomorphisms identifies
the set of isomorphism classes with the product of those on the pieces. -/
theorem bijective_pi_moduliFunctor_map_of_disjoint
    (h : F.IsStackFor (Presieve.ofArrows X f)) :
    Function.Bijective fun (x : F.moduliFunctor.obj (op S)) i ↦ F.moduliFunctor.map (f i).op x := by
  refine ⟨F.injective_pi_moduliFunctor_map_of_disjoint (fun i j hij Y a b e M N ↦
    by
      have := (hd hij a b e M N).some
      infer_instance) h.isPrestackFor, fun x ↦ ?_⟩
  choose M hM using fun i ↦ F.moduliClass_surjective _ (x i)
  have he := (F.isStackFor_ofArrows_iff f).mp h
  obtain ⟨N, ⟨e⟩⟩ := he.essSurj.mem_essImage (DescentData.ofDisjoint F hd M)
  refine ⟨F.moduliClass N, funext fun i ↦ ?_⟩
  simp only [moduliFunctor_map_moduliClass]
  refine Eq.trans (F.moduliClass_eq_iff.mpr ⟨?_⟩) (hM i)
  simpa only [DescentData.ofDisjoint_obj] using! DescentData.isoApp e i

end CategoryTheory.Pseudofunctor
