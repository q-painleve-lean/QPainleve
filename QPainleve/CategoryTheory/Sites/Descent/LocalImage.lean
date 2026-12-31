/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-! # Isomorphisms and pullbacks of local-image sieves -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) {U V : C}

/-- Isomorphic objects lift over the same arrows. -/
theorem localImageSieve_eq_of_iso {x y : G.obj (.mk (op U))} (e : x ≅ y) :
    η.localImageSieve x = η.localImageSieve y := by
  ext T f
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso ((G.map f.op.toLoc).toFunctor.mapIso e)

/-- Pulling back an object pulls back its local-image sieve. -/
theorem localImageSieve_map (x : G.obj (.mk (op U))) (f : V ⟶ U) :
    η.localImageSieve ((G.map f.op.toLoc).toFunctor.obj x) =
      (η.localImageSieve x).pullback f := by
  ext T g
  change η.localImageSieve _ g ↔ η.localImageSieve x (g ≫ f)
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso
    ((Cat.Hom.toNatIso (G.mapComp f.op.toLoc g.op.toLoc)).app x).symm

/-- If two local-image sieves are represented by monomorphisms, the
representatives form a pullback along any map relating the objects. -/
theorem exists_isPullback_of_localImageSieve {X Y : C} (x : G.obj (.mk (op U)))
    (f : V ⟶ U) (i : X ⟶ U) (j : Y ⟶ V) [Mono i] [Mono j]
    (hi : ∀ ⦃T⦄ (a : T ⟶ U), η.localImageSieve x a ↔ ∃! b : T ⟶ X, b ≫ i = a)
    (hj : ∀ ⦃T⦄ (a : T ⟶ V), η.localImageSieve ((G.map f.op.toLoc).toFunctor.obj x) a ↔
      ∃! b : T ⟶ Y, b ≫ j = a) :
    ∃ g : Y ⟶ X, IsPullback j g f i := by
  rw [η.localImageSieve_map] at hj
  have hj' := (hj j).mpr ⟨𝟙 _, Category.id_comp _, fun _ h ↦
    (cancel_mono j).mp (h.trans (Category.id_comp _).symm)⟩
  obtain ⟨g, hg, -⟩ := (hi (j ≫ f)).mp hj'
  refine ⟨g, IsPullback.mk' hg.symm (fun _ _ _ e _ ↦ (cancel_mono j).mp e) ?_⟩
  intro T a b hab
  have ha : η.localImageSieve x (a ≫ f) :=
    (hi _).mpr ⟨b, hab.symm, fun _ h ↦ (cancel_mono i).mp (h.trans hab)⟩
  obtain ⟨l, hl, -⟩ := (hj a).mp ha
  refine ⟨l, hl, (cancel_mono i).mp ?_⟩
  rw [Category.assoc, hg, ← Category.assoc, hl, hab]

end CategoryTheory.Pseudofunctor.StrongTrans
