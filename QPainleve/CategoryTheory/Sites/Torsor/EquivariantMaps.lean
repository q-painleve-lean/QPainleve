/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.WithMap.Basic
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Elements

/-!
# Equivariant maps as a presheaf on the category of torsors

Restriction along a morphism over a base arrow pulls back the target map
and precomposes with the fibre morphism. The category of torsors with a
map is the opposite of the category of elements of this presheaf.
-/

public noncomputable section

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe u v w

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {G : Sheaf J GrpCat.{w}}
    (X : MulActionSheaf G) {P Q R : ∫ᶜ (Sheaf.torsorPseudofunctor G)}

/-- Equivariant maps from a torsor to the restriction of the given target. -/
abbrev Maps (P : ∫ᶜ (Sheaf.torsorPseudofunctor G)) :=
  (Torsor.toMulActionSheaf (G.over P.base)).obj P.fiber ⟶ X.over P.base

/-- Restrict an equivariant map along a morphism in the total category of torsors. -/
def restrictAlong (f : P ⟶ Q) (t : X.Maps Q) : X.Maps P :=
  (Torsor.toMulActionSheaf _).map f.fiber ≫ (MulActionSheaf.overMapPullback f.base).map t

/-- Restriction first pulls back and then precomposes with the given torsor map. -/
theorem restrictAlong_def (f : P ⟶ Q) (t : X.Maps Q) :
    X.restrictAlong f t =
      (Torsor.toMulActionSheaf _).map f.fiber ≫ (MulActionSheaf.overMapPullback f.base).map t :=
  by rfl

@[simp] theorem restrictAlong_id (t : X.Maps P) : X.restrictAlong (𝟙 P) t = t := by
  let A : TorsorWithMap X P.base := CostructuredArrow.mk (Y := P.fiber) t
  have he := CostructuredArrow.w ((TorsorWithMap.overMapPullbackId X P.base).inv.app A)
  rw [TorsorWithMap.overMapPullbackId_inv_app_left] at he
  exact he

@[simp] theorem restrictAlong_comp (f : P ⟶ Q) (g : Q ⟶ R) (t : X.Maps R) :
    X.restrictAlong (f ≫ g) t = X.restrictAlong f (X.restrictAlong g t) := by
  let A : TorsorWithMap X R.base := CostructuredArrow.mk (Y := R.fiber) t
  let B : TorsorWithMap X Q.base := CostructuredArrow.mk (Y := Q.fiber) (X.restrictAlong g t)
  let h : B ⟶ (TorsorWithMap.overMapPullback g.base).obj A :=
    CostructuredArrow.homMk g.fiber rfl
  have he := CostructuredArrow.w ((TorsorWithMap.overMapPullback f.base).map h ≫
    (TorsorWithMap.overMapPullbackCompSymm X g.base f.base (f.base ≫ g.base) rfl).inv.app A)
  rw [CostructuredArrow.comp_left, TorsorWithMap.overMapPullback_map_left,
    TorsorWithMap.overMapPullbackCompSymm_inv_app_left] at he
  unfold restrictAlong
  erw [categoryStruct_comp_fiber, CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg ((Torsor.toMulActionSheaf _).map f.fiber ≫ ·) he

/-- The presheaf of equivariant maps on torsors, including changes of base. -/
@[expose, simps obj] def mapsPresheaf :
    (∫ᶜ (Sheaf.torsorPseudofunctor G))ᵒᵖ ⥤ Type (max u v w) where
  obj P := X.Maps P.unop
  map f := TypeCat.ofHom (X.restrictAlong f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun t ↦ X.restrictAlong_id t
  map_comp f g := ConcreteCategory.hom_ext _ _ fun t ↦ X.restrictAlong_comp g.unop f.unop t

@[simp] theorem mapsPresheaf_map (f : P ⟶ Q) (t : X.Maps Q) :
    X.mapsPresheaf.map f.op t = X.restrictAlong f t := rfl

section Total

variable {A B : ∫ᶜ (torsorWithMapPseudofunctor X)}

/-- On total categories the projection keeps exactly the underlying torsor map. -/
@[simp↓] theorem map_torsorWithMapForget_fiber (f : A ⟶ B) :
    ((Pseudofunctor.CoGrothendieck.map (torsorWithMapForget X)).map f).fiber =
      f.fiber.left := by
  erw [Pseudofunctor.CoGrothendieck.map_map_fiber,
    torsorWithMapForget_naturality_hom_toNatTrans_app X f.base.op.toLoc B.fiber]
  exact Category.comp_id _

local notation "π₀" => Pseudofunctor.CoGrothendieck.map (torsorWithMapForget X)

/-- Record a torsor with its equivariant map as an element over the underlying torsor. -/
@[expose] def toMapElements :
    ∫ᶜ (torsorWithMapPseudofunctor X) ⥤ X.mapsPresheaf.Elementsᵒᵖ where
  obj A := op (X.mapsPresheaf.elementsMk (op ((π₀).obj A)) A.fiber.hom)
  map {A B} f := Quiver.Hom.op (Functor.Elements.homMk ((π₀).map f).op (by
    change X.restrictAlong ((π₀).map f) B.fiber.hom = A.fiber.hom
    unfold restrictAlong
    rw [map_torsorWithMapForget_fiber]
    exact CostructuredArrow.w f.fiber))
  map_id A := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.Hom.ext
    exact congrArg Quiver.Hom.op ((π₀).map_id A)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.Hom.ext
    exact congrArg Quiver.Hom.op ((π₀).map_comp f g)

/-- The transformation to elements lies over the usual projection to torsors. -/
theorem toMapElements_comp_π :
    X.toMapElements ⋙ (Functor.Elements.π X.mapsPresheaf).leftOp = π₀ := by rfl

/-- The object of the category of elements has the original equivariant map as its value. -/
@[simp] theorem toMapElements_obj_val (A : ∫ᶜ (torsorWithMapPseudofunctor X)) :
    (X.toMapElements.obj A).unop.val = A.fiber.hom := rfl

@[simp] theorem toMapElements_map_hom (f : A ⟶ B) :
    (X.toMapElements.map f).unop.hom = ((π₀).map f).op := rfl

@[simp] theorem toMapElements_obj_obj (A : ∫ᶜ (torsorWithMapPseudofunctor X)) :
    (X.toMapElements.obj A).unop.obj = op ((π₀).obj A) := rfl

/-- Reassemble a torsor with its equivariant map, retaining the supplied base arrow.
The fibre projection depends on the object and base arrow. -/
@[expose, simps! obj_base obj_fiber_left obj_fiber_hom map_base map_fiber_left]
def fromMapElements :
    X.mapsPresheaf.Elementsᵒᵖ ⥤ ∫ᶜ (torsorWithMapPseudofunctor X) where
  obj A := ⟨A.unop.obj.unop.base,
    CostructuredArrow.mk (Y := A.unop.obj.unop.fiber) A.unop.val⟩
  map {A B} f := ⟨f.unop.hom.unop.base, CostructuredArrow.homMk f.unop.hom.unop.fiber
    ((X.restrictAlong_def f.unop.hom.unop B.unop.val).symm.trans f.unop.map_val)⟩
  map_id A := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    apply CostructuredArrow.hom_ext
    erw [categoryStruct_id_fiber (F := torsorWithMapPseudofunctor X),
      torsorWithMapPseudofunctor_mapId_inv_app_left]
    rfl
  map_comp f g := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    apply CostructuredArrow.hom_ext
    erw [categoryStruct_comp_fiber (F := torsorWithMapPseudofunctor X),
      CostructuredArrow.comp_left, CostructuredArrow.comp_left,
      torsorWithMapPseudofunctor_mapComp_inv_app_left]
    rfl

/-- Reassembly followed by forgetting keeps the underlying torsor and base map. -/
theorem fromMapElements_comp_forget :
    X.fromMapElements ⋙ π₀ = (Functor.Elements.π X.mapsPresheaf).leftOp := by
  refine Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  erw [eqToHom_refl, Category.comp_id]
  exact X.map_torsorWithMapForget_fiber (X.fromMapElements.map f)

/-- A torsor with an equivariant map is equivalently an element of the presheaf
of equivariant maps, contravariantly in the underlying torsor. -/
def mapElementsEquivalence :
    ∫ᶜ (torsorWithMapPseudofunctor X) ≌ X.mapsPresheaf.Elementsᵒᵖ where
  functor := X.toMapElements
  inverse := X.fromMapElements
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    symm
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    apply CostructuredArrow.hom_ext
    exact X.map_torsorWithMapForget_fiber f)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    erw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.Hom.ext
    apply Quiver.Hom.unop_inj
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    erw [eqToHom_refl, Category.comp_id]
    exact X.map_torsorWithMapForget_fiber (X.fromMapElements.map f))
  functor_unitIso_comp A := by
    change X.toMapElements.map (𝟙 A) ≫ 𝟙 _ = 𝟙 _
    rw [Functor.map_id, Category.id_comp]

@[simp] theorem mapElementsEquivalence_functor :
    X.mapElementsEquivalence.functor = X.toMapElements := by rfl

@[simp] theorem mapElementsEquivalence_inverse :
    X.mapElementsEquivalence.inverse = X.fromMapElements := by rfl

end Total

end CategoryTheory.Sheaf.MulActionSheaf
