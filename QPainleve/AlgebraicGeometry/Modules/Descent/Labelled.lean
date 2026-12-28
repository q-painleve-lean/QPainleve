/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Subobject
public import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Equiv
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.OnObject

/-!
# Simultaneous descent of actions and labelled subobjects

The compatibility conditions refer only to the local objects and the
transitions of the underlying quasicoherent descent datum. For each
realization the global action and the global steps are uniquely determined.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod.Labelled
open CategoryTheory.Mod (Labelled)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I G : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {D : qcohPseudofunctor.DescentData f}

/-- A local action and labelled family of steps on each component of the datum. -/
abbrev LocalStructures (I G : Type*) (B : ∀ l, (T l).Modules) [∀ l, MonObj (B l)]
    (D : qcohPseudofunctor.DescentData f) :=
  ∀ l, OnObject I G (B l) (descentComponent D l)

variable {W : QuasicoherentSheaf Y} (u : (qcohPseudofunctor.toDescentData f).obj W ≅ D)

local notation "E[" l "]" => qcohPullbackIsoOfToDescentDataIso u l
local notation "S" => OnObject I G A (ObjectProperty.FullSubcategory.obj W : Y.Modules)

/-- Restriction to every component with the given underlying identifications. -/
def restrictDescentStructure (X : S) : LocalStructures I G B D :=
  fun l ↦ (restrictDescentAction a u X.1 l, fun i n ↦ restrictDescentSubobject u (X.2 i n) l)

@[simp] theorem restrictDescentStructure_fst (X : S) (l : J) :
    (restrictDescentStructure a u X l).1 = restrictDescentAction a u X.1 l := by rfl

@[simp] theorem restrictDescentStructure_snd_apply (X : S) (l : J) (i : I) (n : G) :
    (restrictDescentStructure a u X l).2 i n = restrictDescentSubobject u (X.2 i n) l := by rfl

theorem restrictDescentStructure_apply (X : S) (l : J) :
    restrictDescentStructure a u X l =
      OnObject.restrict (pullback (f l)) (a l) E[l] (pulled (f l)) X := by
  apply Prod.ext
  · erw [OnObject.restrict_fst]
    rfl
  · funext i n
    erw [OnObject.restrict_snd_apply]
    exact restrictDescentSubobject_apply u (X.2 i n) l

variable (Z : LocalStructures I G B D)

/-- The restriction equation splits into the action and each individual step. -/
theorem eq_restrictDescentStructure_iff (X : S) :
    Z = restrictDescentStructure a u X ↔
      (fun l ↦ (Z l).1) = restrictDescentAction a u X.1 ∧
        ∀ i n, (fun l ↦ (Z l).2 i n) = restrictDescentSubobject u (X.2 i n) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨hm, hU⟩
    exact funext fun l ↦ Prod.ext (congrFun hm l)
      (funext fun i ↦ funext fun n ↦ congrFun (hU i n) l)

section

variable (X : OnObject I G A (W.obj : Y.Modules))

local notation "M[" l "]" => Functor.obj (Mod.comap (a l))
  (Functor.obj (Functor.mapMod (pullback (f l)) A) (Labelled.W (OnObject.labelled X)))

/-- Restriction is characterized by unique lifts of the given underlying
identifications, with no covering hypothesis. -/
theorem eq_restrictDescentStructure_iff_lifts :
    Z = restrictDescentStructure a u X ↔ ∀ l,
      ∃! t : (Z l).labelled ⟶
        (⟨M[l], fun i n ↦ pulled (f l) (X.2 i n)⟩ : Labelled I G (B l)),
        t.iso.hom.hom = (E[l]).inv := by
  rw [funext_iff]
  refine forall_congr' fun l ↦ ?_
  erw [restrictDescentStructure_apply]
  exact OnObject.eq_restrict_iff (pullback (f l)) (a l) E[l] (pulled (f l)) X (Z l)

end

/-- After fixing the ambient realization, restriction is injective even on
structures whose steps need not be quasicoherent. Epimorphisms of coefficient
algebras suffice because linearity of the ambient identity can be checked locally. -/
theorem restrictDescentStructure_injective [∀ l, Epi (a l)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) :
    Function.Injective (restrictDescentStructure (I := I) (G := G) a u) := by
  intro X X' h
  obtain ⟨hm, hU⟩ := (eq_restrictDescentStructure_iff a u _ X').mp h
  apply Prod.ext
  · exact restrictDescentAction_injective a u hf hm
  · funext i n
    exact restrictDescentSubobject_injective u hf (hU i n)

variable [∀ l, IsIso (a l)]

/-- Transitions preserve both the module structures and every labelled step. -/
structure HasDescentStructure : Prop where
  /-- The sheaf transitions are linear for the comparison of the algebras. -/
  actions : HasDescentActions a D (fun l ↦ (Z l).1)
  /-- All steps agree under the very same transitions. -/
  steps : ∀ i n, HasDescentSubobjects D (fun l ↦ (Z l).2 i n)

/-- Restrictions satisfy both overlap conditions, with no covering hypothesis. -/
theorem hasDescentStructure_restrict (X : S) :
    HasDescentStructure a (restrictDescentStructure a u X) := by
  exact ⟨hasDescentActions_restrict a u X.1,
    fun i n ↦ hasDescentSubobjects_restrict u (X.2 i n)⟩

variable (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

variable [∀ l, Flat (f l)]

/-- The two overlap conditions are necessary and sufficient for unique descent.
No order or rank conditions on the family of subobjects are imposed here. -/
theorem hasDescentStructure_iff_existsUnique
    (hZ : ∀ l i n, ((Z l).2 i n : (T l).Modules).IsQuasicoherent) :
    HasDescentStructure a Z ↔ ∃! X : S,
      (∀ i n, (X.2 i n : Y.Modules).IsQuasicoherent) ∧ Z = restrictDescentStructure a u X := by
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ :=
      (hasDescentActions_iff_existsUnique_restriction a u hf _).mp h.actions
    have H (i : I) (n : G) := (hasDescentSubobjects_iff_existsUnique
      (fun l ↦ (Z l).2 i n) u hf (fun l ↦ hZ l i n)).mp (h.steps i n)
    choose U hU using fun i n ↦ (H i n).exists
    have he := (eq_restrictDescentStructure_iff a u Z (r, U)).mpr
      ⟨hr, fun i n ↦ (hU i n).2⟩
    exact ⟨(r, U), ⟨fun i n ↦ (hU i n).1, he⟩,
      fun _ ht ↦ restrictDescentStructure_injective a u hf (ht.2.symm.trans he)⟩
  · rintro ⟨X, ⟨_, rfl⟩, _⟩
    exact hasDescentStructure_restrict a u X

end AlgebraicGeometry.Scheme.Modules
