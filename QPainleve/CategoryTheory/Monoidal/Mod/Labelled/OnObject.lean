/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Restriction

/-!
# Labelled module structures on a prescribed object

Recording the action and the steps on a fixed object allows us to express
uniqueness by equality. Their restriction along a map of algebras and an
identification of objects, for any prescribed operation on subobjects,
is characterized by a unique lifting property.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.Mod.Labelled

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {I G : Type*} {A : C} [MonObj A]
    {B : D} [MonObj B] {W : C} {V : D}

/-- An action and indexed steps on a fixed object, before imposing any conditions. -/
abbrev OnObject (I G : Type*) (A : C) [MonObj A] (W : C) :=
  ModObj A W × (I → G → Subobject W)

namespace OnObject

/-- Bundle the data as an object of the labelled groupoid. -/
@[simps! W step] abbrev labelled (X : OnObject I G A W) : Labelled I G A :=
  ⟨{ X := W, mod := X.1 }, X.2⟩

variable (F : C ⥤ D) [F.LaxMonoidal] (a : B ⟶ F.obj A) [IsMonHom a]
    (u : F.obj W ≅ V) (σ : Subobject W → Subobject (F.obj W))

/-- Transfer the restricted action and the steps obtained by `σ` to the target object. -/
def restrict (X : OnObject I G A W) : OnObject I G B V :=
  ⟨Mod.restrictAction F a u X.1,
    fun i n ↦ Subobject.mapIsoToOrderIso u (σ (X.2 i n))⟩

@[simp] theorem restrict_fst (X : OnObject I G A W) :
    (restrict F a u σ X).1 = Mod.restrictAction F a u X.1 := by rfl

@[simp] theorem restrict_snd_apply (X : OnObject I G A W) (i : I) (n : G) :
    (restrict F a u σ X).2 i n =
      Subobject.mapIsoToOrderIso u (σ (X.2 i n)) := by rfl

variable (X : OnObject I G A W) (Z : OnObject I G B V)

local notation "M" => Functor.obj (Mod.comap a)
  (Functor.obj (Functor.mapMod F A) (Labelled.W (labelled X)))

/-- The prescribed identification lifts to the labelled groupoid exactly
when the target structure is the restriction. -/
theorem eq_restrict_iff :
    Z = restrict F a u σ X ↔
      ∃! t : labelled Z ⟶ (⟨M, fun i n ↦ σ (X.2 i n)⟩ :
          Labelled I G B),
        t.iso.hom.hom = u.inv := by
  rw [Prod.ext_iff, restrict_fst, Mod.eq_restrictAction_iff_exists_iso]
  have hs : Z.2 = (restrict F a u σ X).2 ↔ ∀ i n,
      Subobject.mapIsoToOrderIso u.symm (Z.2 i n) =
        σ (X.2 i n) := by
    rw [funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [funext_iff]
    refine forall_congr' fun n ↦ ?_
    rw [restrict_snd_apply]
    exact (Subobject.mapIsoToOrderIso u).toEquiv.symm_apply_eq.symm
  rw [hs]
  constructor
  · rintro ⟨⟨g, hg⟩, h⟩
    have hu : (Mod.forget B).mapIso g = u.symm := Iso.ext hg
    refine ⟨⟨g, fun i n ↦ ?_⟩, hg, ?_⟩
    · exact (congrArg (fun z ↦ Subobject.mapIsoToOrderIso z (Z.2 i n)) hu).trans (h i n)
    · intro t ht
      exact Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ (ht.trans hg.symm)))
  · rintro ⟨t, ht, _⟩
    have hu : (Mod.forget B).mapIso t.iso = u.symm := Iso.ext ht
    refine ⟨⟨t.iso, ht⟩, fun i n ↦ ?_⟩
    exact (congrArg (fun z ↦ Subobject.mapIsoToOrderIso z (Z.2 i n)) hu.symm).trans
      (t.map_step i n)

end OnObject

end CategoryTheory.Mod.Labelled
