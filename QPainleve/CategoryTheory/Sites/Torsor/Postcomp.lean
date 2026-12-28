/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic

/-!
# Changing the target of an equivariant map

An equivariant map induces a morphism of quotient stacks by postcomposition.
A monomorphism on the slice induces a fully faithful functor on that fibre.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Postcomposition by a mono induces a fully faithful functor on costructured arrows. -/
def CategoryTheory.CostructuredArrow.mapFullyFaithful {C D : Type*} [Category* C] [Category* D]
    {S : C ⥤ D} {T T' : D} (m : T ⟶ T') [Mono m] :
    (CostructuredArrow.map (S := S) m).FullyFaithful where
  preimage {A B} g := CostructuredArrow.homMk g.left ((cancel_mono m).mp (by
    erw [Category.assoc]
    exact CostructuredArrow.w g))
  map_preimage _ := rfl
  preimage_map _ := rfl

namespace CategoryTheory.Sheaf.MulActionSheaf

universe u

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{u}}
    {X Y : MulActionSheaf G} (f : X ⟶ Y) {U V : C}

/-- An equivariant map injective on sections is a monomorphism. -/
theorem mono_of_injective (hf : ∀ T, Function.Injective (f.hom.hom.app T)) : Mono f where
  right_cancellation {Z} a b hab := by
    apply hom_ext
    apply Sheaf.hom_ext
    ext T p
    apply hf T
    exact congrArg (fun z ↦ z.hom.hom.app T p) hab

/-- Componentwise injectivity gives a monomorphism on every slice. -/
theorem mono_over_of_injective (U : C) (hf : ∀ T, Function.Injective (f.hom.hom.app T)) :
    Mono ((overFunctor U).map f) :=
  mono_of_injective ((overFunctor U).map f) fun T ↦ hf (op T.unop.left)

namespace TorsorWithMap

/-- Postcomposition changes only the map to the target of the action. -/
abbrev postcomp (U : C) : TorsorWithMap X U ⥤ TorsorWithMap Y U :=
  CostructuredArrow.map ((overFunctor U).map f)

/-- Postcomposition and pullback commute strictly. -/
theorem postcomp_overMapPullback (a : V ⟶ U) :
    postcomp f U ⋙ overMapPullback a = overMapPullback a ⋙ postcomp f V := by rfl

/-- Postcomposition preserves the underlying torsor. -/
@[simp] theorem postcomp_obj_left (A : TorsorWithMap X U) :
    ((postcomp f U).obj A).left = A.left := rfl

/-- Postcomposition acts on the equivariant map by the restriction of `f`. -/
@[simp] theorem postcomp_obj_hom (A : TorsorWithMap X U) :
    ((postcomp f U).obj A).hom = A.hom ≫ (overFunctor U).map f := by rfl

/-- Postcomposition preserves the underlying torsor morphism. -/
@[simp] theorem postcomp_map_left {A B : TorsorWithMap X U} (a : A ⟶ B) :
    ((postcomp f U).map a).left = a.left := by rfl

/-- Postcomposition by the identity is the identity functor. -/
@[simp] theorem postcomp_id (X : MulActionSheaf G) (U : C) :
    postcomp (𝟙 X) U = 𝟭 _ := by
  unfold postcomp
  rw [Functor.map_id]
  exact congrArg Cat.Hom.toFunctor ((CostructuredArrow.functor _).map_id _)

/-- Postcomposition is functorial in the target. -/
@[simp] theorem postcomp_comp {Z : MulActionSheaf G} (g : Y ⟶ Z) (U : C) :
    postcomp (f ≫ g) U = postcomp f U ⋙ postcomp g U := by
  unfold postcomp
  rw [Functor.map_comp]
  exact congrArg Cat.Hom.toFunctor ((CostructuredArrow.functor _).map_comp _ _)

/-- Postcomposition by an inclusion preserves and reflects arrows. -/
def postcompFullyFaithful (U : C) [Mono ((overFunctor U).map f)] :
    (postcomp f U).FullyFaithful :=
  CostructuredArrow.mapFullyFaithful ((overFunctor U).map f)


/-- The preimage of an arrow under postcomposition has the same torsor map. -/
@[simp] theorem postcompFullyFaithful_preimage_left [Mono ((overFunctor U).map f)]
    {A B : TorsorWithMap X U} (g : (postcomp f U).obj A ⟶ (postcomp f U).obj B) :
    ((postcompFullyFaithful f U).preimage g).left = g.left := by rfl

end TorsorWithMap

open TorsorWithMap

/-- An equivariant map of targets induces a morphism of quotient stacks. -/
-- The naturality components have dependent endpoints. The formulas below require
-- the component functor to reduce to postcomposition, as in `torsorWithMapForget`.
@[expose] def torsorWithMapPostcomp : torsorWithMapPseudofunctor X ⟶ torsorWithMapPseudofunctor Y :=
  Pseudofunctor.StrongTrans.ofComponents (F := torsorWithMapPseudofunctor X)
    (H := torsorWithMapPseudofunctor Y) (fun U ↦ postcomp f U.as.unop)
    (fun _ ↦ Iso.refl _)
    (fun _ _ ↦ by
      refine (Category.id_comp _).trans ?_
      apply CostructuredArrow.hom_ext
      erw [postcomp_map_left f, torsorWithMapPseudofunctor_mapId_hom_app_left,
        torsorWithMapPseudofunctor_mapId_hom_app_left]
      rfl)
    (fun _ g _ ↦ Category.comp_eq_comp_comp_of_eq_id rfl rfl
      ((TorsorWithMap.overMapPullback (X := Y) g.as.unop).map_id _) (by
        apply CostructuredArrow.hom_ext
        erw [postcomp_map_left f, torsorWithMapPseudofunctor_mapComp_hom_app_left,
          torsorWithMapPseudofunctor_mapComp_hom_app_left]
        rfl))

/-- Each component acts by postcomposition on its fibre. -/
@[simp] theorem torsorWithMapPostcomp_app_toFunctor (U : LocallyDiscrete Cᵒᵖ) :
    ((torsorWithMapPostcomp f).app U).toFunctor = postcomp f U.as.unop := by rfl

/-- The pullback comparison is the identity. -/
@[simp] theorem torsorWithMapPostcomp_naturality_hom_app {U V : LocallyDiscrete Cᵒᵖ}
    (a : U ⟶ V) (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapPostcomp f).naturality a).hom.toNatTrans.app A =
      𝟙 ((postcomp f V.as.unop).obj ((TorsorWithMap.overMapPullback a.as.unop).obj A)) := by rfl

/-- The inverse pullback comparison is the identity. -/
@[simp] theorem torsorWithMapPostcomp_naturality_inv_app {U V : LocallyDiscrete Cᵒᵖ}
    (a : U ⟶ V) (A : TorsorWithMap X U.as.unop) :
    ((torsorWithMapPostcomp f).naturality a).inv.toNatTrans.app A =
      𝟙 ((postcomp f V.as.unop).obj ((TorsorWithMap.overMapPullback a.as.unop).obj A)) := by rfl

end CategoryTheory.Sheaf.MulActionSheaf
