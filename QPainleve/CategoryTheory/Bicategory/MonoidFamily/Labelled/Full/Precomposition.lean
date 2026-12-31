/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Full.Transitions
import TauCeti.CategoryTheory.Bicategory.Functor.Prelax
import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Restriction of labelled modules along a composite diagram

For a family of monoids over a diagram of monoidal categories, restrict the
scalars and a property of labelled modules simultaneously. Comparing the
underlying morphisms proves compatibility with the unit and composition
constraints, including when the indexing functor only preserves composition
propositionally.
-/

public noncomputable section

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Obj

namespace CategoryTheory.Pseudofunctor.MonoidFamily

variable {B C D : Type*} [Category* B] [Category* C] [Category* D]

variable {F : LocallyDiscrete B ⥤ᵖ Cat}
    [∀ X, MonoidalCategory (F.obj X)]
    [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]

variable {S : C ⥤ B} (A : MonoidFamily (S.toPseudofunctor.comp F)) (P : D ⥤ C)

local notation "H" => S.toPseudofunctor.comp F
local notation "K" => Pseudofunctor.comp (CategoryTheory.Functor.toPseudofunctor (P ⋙ S)) F

variable [∀ X, Balanced ((S.toPseudofunctor.comp F).obj X)]
    [∀ X, HasImages ((S.toPseudofunctor.comp F).obj X)]
    [∀ X, HasEqualizers ((S.toPseudofunctor.comp F).obj X)]
    [∀ {X Y} (f : X ⟶ Y), ((S.toPseudofunctor.comp F).map f).toFunctor.PreservesEpimorphisms]

local instance (X : LocallyDiscrete D) : HasImages ((K).obj X) :=
  inferInstanceAs (HasImages ((H).obj (P.toPseudofunctor.obj X)))

local instance (X : LocallyDiscrete D) : HasEqualizers ((K).obj X) :=
  inferInstanceAs (HasEqualizers ((H).obj (P.toPseudofunctor.obj X)))

local instance (X : LocallyDiscrete D) : Balanced ((K).obj X) :=
  inferInstanceAs (Balanced ((H).obj (P.toPseudofunctor.obj X)))

local instance {X Y : LocallyDiscrete D} (f : X ⟶ Y) :
    ((K).map f).toFunctor.PreservesEpimorphisms :=
  inferInstanceAs ((H).map (P.toPseudofunctor.map f)).toFunctor.PreservesEpimorphisms

variable [(S.toPseudofunctor.comp F).HasMonoidalComparisons]

local instance : (K).HasMonoidalComparisons where
  mapId X := by
    have h {U : LocallyDiscrete C} (f : U ⟶ U) (hf : f = 𝟙 U) :
        NatTrans.IsMonoidal (F₂ := 𝟭 ((H).obj U)) ((H).mapId' f hf).hom.toNatTrans := by
      subst f
      rw [mapId'_eq_mapId]
      exact HasMonoidalComparisons.mapId (F := H) U
    rw [toPseudofunctor_comp_comp_mapId, comp_mapId_eq_mapId']
    exact h _ _
  mapComp f g := by
    have h {U V W : LocallyDiscrete C} (a : U ⟶ V) (b : V ⟶ W) (c : U ⟶ W)
        (hc : a ≫ b = c) : NatTrans.IsMonoidal
          (F₂ := ((H).map a).toFunctor ⋙ ((H).map b).toFunctor)
          ((H).mapComp' a b c hc).hom.toNatTrans := by
      subst c
      rw [mapComp'_eq_mapComp]
      exact HasMonoidalComparisons.mapComp (F := H) a b
    rw [toPseudofunctor_comp_comp_mapComp, comp_mapComp_eq_mapComp']
    exact h _ _ _ _

variable {I G : Type*} (Q : (A.labelled I G).ObjectProperty)

/-- Test the original property at the image vertex of the diagram. -/
def precompProperty : ((A.precomp P).labelled I G).ObjectProperty where
  prop X := Q.prop (P.toPseudofunctor.obj X)

@[simp] theorem precompProperty_prop (X : LocallyDiscrete D)
    (V : ((A.precomp P).labelled I G).obj X) :
    (A.precompProperty P Q).prop X V ↔ Q.prop (P.toPseudofunctor.obj X) V := by rfl

variable [Q.IsClosedUnderMapObj]

instance : (A.precompProperty P Q).IsClosedUnderMapObj where
  map_obj h f := Q.map_obj h (P.toPseudofunctor.map f)

/-- Restriction commutes with forming the full subcategory of labelled modules. -/
@[simp] theorem precompProperty_fullsubcategory :
    (A.precompProperty P Q).fullsubcategory =
      P.toPseudofunctor.comp Q.fullsubcategory := by
  refine Pseudofunctor.hext
    (PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) fun {a b f g} η ↦ ?_)
    (fun X ↦ heq_of_eq (Iso.ext ?_)) (fun {a b c} f g ↦ heq_of_eq (Iso.ext ?_))
  · obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 f), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    rfl
  · rw [comp_mapId_eq_mapId']
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext V
    refine ObjectProperty.hom_ext _ (Mod.Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ ?_)))
    refine ((A.precomp P).labelled_fullsubcategory_mapId_hom (A.precompProperty P Q)
      (X := X) V).trans ?_
    rw [toPseudofunctor_comp_comp_mapId, comp_mapId_eq_mapId']
    exact (A.labelled_fullsubcategory_mapId'_hom Q _ _ V).symm
  · rw [comp_mapComp_eq_mapComp']
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext V
    refine ObjectProperty.hom_ext _ (Mod.Labelled.hom_ext (Iso.ext (Mod.hom_ext _ _ ?_)))
    refine ((A.precomp P).labelled_fullsubcategory_mapComp_hom (A.precompProperty P Q)
      f g V).trans ?_
    rw [toPseudofunctor_comp_comp_mapComp, comp_mapComp_eq_mapComp']
    exact (A.labelled_fullsubcategory_mapComp'_hom Q _ _ _ _ V).symm

end CategoryTheory.Pseudofunctor.MonoidFamily
