/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor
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

/-- Over an object covered by the empty family, prestack descent
makes every morphism set a singleton. -/
theorem nonempty_unique_hom_of_isPrestackFor_bot (h : F.IsPrestackFor (⊥ : Presieve S))
    (M N : F.obj (.mk (op S))) : Nonempty (Unique (M ⟶ N)) := by
  let f : ∀ i : Empty, (fun _ ↦ S) i ⟶ S := fun i ↦ i.elim
  obtain ⟨e⟩ := (F.isPrestackFor_ofArrows_iff f).mp (by rwa [Presieve.ofArrows_of_isEmpty])
  refine ⟨{ default := e.preimage ⟨fun i ↦ i.elim, by intro _ _ i; exact i.elim⟩
            uniq := fun _ ↦ e.map_injective (DescentData.hom_ext fun i ↦ i.elim) }⟩

variable [∀ i, Mono (f i)]
    (hd : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Nonempty (Unique (M ⟶ N)))

private noncomputable def transition (x : ∀ i, F.obj (.mk (op (X i)))) {Y : C}
    {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (hab : a ≫ f i = b ≫ f j) :
    (F.map a.op.toLoc).toFunctor.obj (x i) ⟶ (F.map b.op.toLoc).toFunctor.obj (x j) := by
  classical
  by_cases h : i = j
  · subst j
    exact eqToHom (by rw [(cancel_mono (f i)).mp hab])
  · exact (hd h a b hab _ _).some.default

private theorem transition_self (x : ∀ i, F.obj (.mk (op (X i)))) {Y : C}
    {i : ι} (a : Y ⟶ X i) : F.transition hd x a a rfl = 𝟙 _ := by
  simp [transition]

private noncomputable def ofDisjoint (x : ∀ i, F.obj (.mk (op (X i)))) : F.DescentData f where
  obj := x
  hom _ _ _ _ a b ha hb := F.transition hd x a b (ha.trans hb.symm)
  pullHom_hom Y' Y g q q' hq i j a b ha hb ga gb hga hgb := by
    subst ga gb
    by_cases h : i = j
    · subst j
      obtain rfl := (cancel_mono (f i)).mp (ha.trans hb.symm)
      simp [transition_self, LocallyDiscreteOpToCat.pullHom]
    · have h' (M N : F.obj (.mk (op Y'))) :=
        (hd h (g ≫ a) (g ≫ b) (by simp [Category.assoc, ha, hb]) M N).some
      exact Subsingleton.elim _ _
  hom_self _ _ _ a _ := F.transition_self hd x a
  hom_comp Y q i j k a b c ha hb hc := by
    by_cases hij : i = j
    · subst j
      obtain rfl := (cancel_mono (f i)).mp (ha.trans hb.symm)
      simp [transition_self]
    · have h (M N : F.obj (.mk (op Y))) := (hd hij a b (ha.trans hb.symm) M N).some
      exact Subsingleton.elim _ _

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
  obtain ⟨N, ⟨e⟩⟩ := he.essSurj.mem_essImage (F.ofDisjoint hd M)
  refine ⟨F.moduliClass N, funext fun i ↦ ?_⟩
  simp only [moduliFunctor_map_moduliClass]
  exact (F.moduliClass_eq_iff.mpr ⟨DescentData.isoApp e i⟩).trans (hM i)

end CategoryTheory.Pseudofunctor
