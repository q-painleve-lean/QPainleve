/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.SigmaOver

/-! # Functors out of the total category of a family over a slice

In a fibre of `sigmaOver F` the base map can vary among objects, but
every morphism has a common base map. Thus functors on this fibre can be
specified independently for each base map, including the test for fullness.
-/

public noncomputable section

open CategoryTheory Opposite Bicategory

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

variable {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}} {T : C}

/-- Every arrow in a total fibre comes from a single summand. -/
@[elab_as_elim]
theorem hom_induction_on {motive : ∀ {X Y : Obj F T}, (X ⟶ Y) → Prop}
    {X Y : Obj F T} (f : X ⟶ Y)
    (h : ∀ (a : T ⟶ S) {x y : F.obj (.mk (op (Over.mk a)))} (g : x ⟶ y),
      motive ((ι F a).map g)) : motive f := by
  obtain ⟨a, x⟩ := X
  obtain ⟨b, y⟩ := Y
  obtain rfl : a = b := Hom.base_eq f
  obtain ⟨g, rfl⟩ := (ι F a).map_surjective (X := x) (Y := y) f
  exact h a g

variable {D : Type*} [Category* D] (A : ∀ a : T ⟶ S, F.obj (.mk (op (Over.mk a))) ⥤ D)

/-- Assemble a family of functors from the fibres over each base map. -/
-- Expose the object projection so the map formula has no transports at either end.
@[expose] def descFunctor : Obj F T ⥤ D := by
  let descMap {X Y : Obj F T} (f : X ⟶ Y) :
      (A X.base).obj X.fiber ⟶ (A Y.base).obj Y.fiber := by
    obtain ⟨a, x⟩ := X
    obtain ⟨b, y⟩ := Y
    have he : a = b := Hom.base_eq f
    subst b
    exact (A a).map ((fullyFaithfulι F a).preimage (X := x) (Y := y) f)
  exact {
    obj X := (A X.base).obj X.fiber
    map := @descMap
    map_id := by
      rintro ⟨a, x⟩
      change (A a).map ((fullyFaithfulι F a).preimage (𝟙 ((ι F a).obj x))) = _
      rw [Functor.FullyFaithful.preimage_id, Functor.map_id]
    map_comp := by
      rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ f g
      obtain rfl : a = b := Hom.base_eq f
      obtain rfl : a = c := Hom.base_eq g
      exact (congrArg (A a).map
        ((fullyFaithfulι F a).preimage_comp (X := x) (Y := y) (Z := z) f g)).trans
          ((A a).map_comp _ _) }

@[simp] theorem descFunctor_obj (X : Obj F T) :
    (descFunctor A).obj X = (A X.base).obj X.fiber := by rfl

@[simp] theorem descFunctor_map_ι (a : T ⟶ S)
    {x y : F.obj (.mk (op (Over.mk a)))} (f : x ⟶ y) :
    (descFunctor A).map ((ι F a).map f) = (A a).map f := by
  change (A a).map ((fullyFaithfulι F a).preimage ((ι F a).map f)) = _
  rw [Functor.FullyFaithful.preimage_map]

/-- Restricting the assembled functor to a summand recovers that summand. -/
def ιCompDescFunctorIso (a : T ⟶ S) : ι F a ⋙ descFunctor A ≅ A a :=
  NatIso.ofComponents (fun x ↦ Iso.refl ((A a).obj x)) (by
    intro x y g
    erw [Functor.comp_map, descFunctor_map_ι, Category.comp_id, Category.id_comp])

@[simp] theorem ιCompDescFunctorIso_hom_app (a : T ⟶ S) (x : F.obj (.mk (op (Over.mk a)))) :
    (ιCompDescFunctorIso A a).hom.app x = 𝟙 ((A a).obj x) := by rfl

@[simp] theorem ιCompDescFunctorIso_inv_app (a : T ⟶ S) (x : F.obj (.mk (op (Over.mk a)))) :
    (ιCompDescFunctorIso A a).inv.app x = 𝟙 ((A a).obj x) := by rfl

/-- A functor out of the total fibre is determined up to isomorphism by its
restrictions to the individual summands. -/
def descFunctorUniq (q : Obj F T ⥤ D) (e : ∀ a, ι F a ⋙ q ≅ A a) :
    q ≅ descFunctor A := by
  refine NatIso.ofComponents (fun X ↦ (e X.base).app X.fiber) ?_
  intro X Y f
  induction f using hom_induction_on with
  | h a g =>
    erw [descFunctor_map_ι]
    exact (e a).hom.naturality g

@[simp] theorem descFunctorUniq_hom_app (q : Obj F T ⥤ D) (e : ∀ a, ι F a ⋙ q ≅ A a)
    (X : Obj F T) :
    (descFunctorUniq A q e).hom.app X = (e X.base).hom.app X.fiber := by rfl

@[simp] theorem descFunctorUniq_inv_app (q : Obj F T ⥤ D) (e : ∀ a, ι F a ⋙ q ≅ A a)
    (X : Obj F T) :
    (descFunctorUniq A q e).inv.app X = (e X.base).inv.app X.fiber := by rfl

/-- Compare a composite out of the total fibre by giving one natural
isomorphism for each base map. -/
def descFunctorCompIso {E : Type*} [Category* E] (G : D ⥤ E)
    (B : ∀ a : T ⟶ S, F.obj (.mk (op (Over.mk a))) ⥤ E)
    (e : ∀ a, A a ⋙ G ≅ B a) : descFunctor A ⋙ G ≅ descFunctor B :=
  descFunctorUniq B _ fun a ↦ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ιCompDescFunctorIso A a) G ≪≫ e a

@[simp] theorem descFunctorCompIso_hom_app {E : Type*} [Category* E] (G : D ⥤ E)
    (B : ∀ a : T ⟶ S, F.obj (.mk (op (Over.mk a))) ⥤ E)
    (e : ∀ a, A a ⋙ G ≅ B a) (X : Obj F T) :
    (descFunctorCompIso A G B e).hom.app X = (e X.base).hom.app X.fiber := by
  change 𝟙 _ ≫ G.map (𝟙 ((A X.base).obj X.fiber)) ≫ (e X.base).hom.app X.fiber = _
  rw [G.map_id, Category.id_comp, Category.id_comp]

@[simp] theorem descFunctorCompIso_inv_app {E : Type*} [Category* E] (G : D ⥤ E)
    (B : ∀ a : T ⟶ S, F.obj (.mk (op (Over.mk a))) ⥤ E)
    (e : ∀ a, A a ⋙ G ≅ B a) (X : Obj F T) :
    (descFunctorCompIso A G B e).inv.app X = (e X.base).inv.app X.fiber := by
  change ((e X.base).inv.app X.fiber ≫ G.map (𝟙 ((A X.base).obj X.fiber))) ≫ 𝟙 _ = _
  erw [G.map_id, Category.comp_id, Category.comp_id]

/-- Apply a family of functors summand by summand. -/
abbrev assemble {H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (q : ∀ i, H.obj i ⥤ K.obj i) (T : C) : Obj H T ⥤ Obj K T :=
  descFunctor fun a ↦ q (.mk (op (Over.mk a))) ⋙ ι K a

section

variable {H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (q : ∀ i, H.obj i ⥤ K.obj i) (r : ∀ i, K.obj i ⥤ H.obj i)
    (d : ∀ i, q i ⋙ r i ≅ 𝟭 _) (T : C)

/-- Assemble a family of cancellations to a cancellation on the total fibre. -/
def assembleCompIso :
    assemble q T ⋙ assemble r T ≅ 𝟭 _ :=
  descFunctorCompIso (fun a ↦ q (.mk (op (Over.mk a))) ⋙ ι K a)
    (assemble r T) (ι H) (fun a ↦
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ιCompDescFunctorIso (fun b ↦ r (.mk (op (Over.mk b))) ⋙ ι H b) a) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (d _) _ ≪≫ Functor.leftUnitor _) ≪≫
    (descFunctorUniq (ι H) (𝟭 _) (fun _ ↦ Functor.rightUnitor _)).symm

@[simp] theorem assembleCompIso_hom_app (x : Obj H T) :
    (assembleCompIso q r d T).hom.app x = (ι H x.base).map ((d _).hom.app x.fiber) := by
  simp only [Functor.comp_obj, Functor.id_obj, assembleCompIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, descFunctorCompIso_hom_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.associator_hom_app, Functor.whiskerLeft_app,
    ιCompDescFunctorIso_hom_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp, descFunctorUniq_inv_app,
    Functor.rightUnitor_inv_app]
  erw [Category.comp_id, Category.id_comp]

@[simp] theorem assembleCompIso_inv_app (x : Obj H T) :
    (assembleCompIso q r d T).inv.app x = (ι H x.base).map ((d _).inv.app x.fiber) := by
  simp only [Functor.id_obj, Functor.comp_obj, assembleCompIso, Iso.trans_inv, Iso.symm_inv,
    NatTrans.comp_app, descFunctorUniq_hom_app, Functor.rightUnitor_hom_app,
    descFunctorCompIso_inv_app, Functor.isoWhiskerRight_inv, Category.assoc,
    Functor.isoWhiskerLeft_inv, Functor.leftUnitor_inv_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.whiskerLeft_app, ιCompDescFunctorIso_inv_app,
    Functor.associator_inv_app, Category.id_comp]
  erw [Category.id_comp, Category.comp_id, Category.comp_id]

end

instance faithful_descFunctor [∀ a, (A a).Faithful] :
    (descFunctor A).Faithful where
  map_injective := by
    rintro ⟨a, x⟩ ⟨b, y⟩ f g h
    obtain rfl : a = b := Hom.base_eq f
    obtain ⟨i, rfl⟩ := (ι F a).map_surjective (X := x) (Y := y) f
    obtain ⟨j, rfl⟩ := (ι F a).map_surjective (X := x) (Y := y) g
    erw [descFunctor_map_ι, descFunctor_map_ι] at h
    rw [(A a).map_injective h]

/-- A functor out of the total fibre is faithful as soon as its restriction
to each summand is faithful. -/
theorem faithful_of_comp_ι (q : Obj F T ⥤ D) (h : ∀ a : T ⟶ S, (ι F a ⋙ q).Faithful) : q.Faithful :=
  Functor.Faithful.of_iso (descFunctorUniq (fun a ↦ ι F a ⋙ q) q (fun _ ↦ Iso.refl _)).symm

/-- When the individual functors are full, the assembled functor
is full precisely when the images of distinct summands have no arrows
between them. -/
theorem full_descFunctor_iff [∀ a, (A a).Full] :
    (descFunctor A).Full ↔
      ∀ a b x y, ((A a).obj x ⟶ (A b).obj y) → a = b := by
  constructor
  · intro h a b x y f
    obtain ⟨m, -⟩ := (descFunctor A).map_surjective (X := (ι F a).obj x)
      (Y := (ι F b).obj y) f
    exact Hom.base_eq m
  · intro h
    constructor
    rintro ⟨a, x⟩ ⟨b, y⟩ f
    obtain rfl := h a b x y f
    obtain ⟨i, hi⟩ := (A a).map_surjective (X := x) (Y := y) f
    exact ⟨(ι F a).map i, (descFunctor_map_ι A a i).trans hi⟩

end CategoryTheory.Pseudofunctor.sigmaOver
