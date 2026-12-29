/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Functor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Assembling a strong transformation from the slice -/

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

variable {C : Type u} [Category.{v} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    (η : F ⟶ G.over S) {T T' T'' : C}

section

variable (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'})

@[simp] theorem ιNatIso_lift_hom_app (g : T' ⟶ T) (a : T ⟶ S)
    (x : F.obj (.mk (op (Over.mk a)))) :
    (ιNatIso F (lift g a)).hom.app x = 𝟙 ((ι F (g ≫ a)).obj ((pull F (lift g a)).obj x)) := by
  apply hom_ext
  rw [ιNatIso_hom_app_fiber, id_fiber]
  exact pullComp_hom_of_left_eq_id F (vert rfl) (vert_rfl (g ≫ a)) (lift g a) (by ext; simp) x

end

/-- Apply the given transformation over the base map carried by the object. -/
abbrev descApp (T : C) : Obj F T ⥤ G.obj (.mk (op T)) :=
  descFunctor (F := F) fun a ↦ (η.app (.mk (op (Over.mk a)))).toFunctor

/-- Base change for the assembled functor. -/
def descIso (g : T' ⟶ T) :
    map F g ⋙ descApp η T' ≅ descApp η T ⋙ (G.map g.op.toLoc).toFunctor := by
  refine NatIso.ofComponents (fun X ↦ η.naturalityObjIso (lift g X.base).op.toLoc X.fiber) ?_
  intro X Y f
  induction f using hom_induction_on with
  | h a i =>
    have H := (ιNatIso F (lift g a)).hom.naturality i
    erw [ιNatIso_lift_hom_app, ιNatIso_lift_hom_app, Category.comp_id, Category.id_comp,
      Functor.comp_map, Functor.comp_map] at H
    erw [Functor.comp_map, Functor.comp_map, ← H, descFunctor_map_ι, descFunctor_map_ι]
    exact η.naturalityObjIso_hom_naturality (lift g a).op.toLoc i

@[simp] theorem descIso_hom_app (g : T' ⟶ T) (X : Obj F T) :
    (descIso η g).hom.app X =
      (η.naturality (lift g X.base).op.toLoc).hom.toNatTrans.app X.fiber := by
  unfold descIso
  exact η.naturalityObjIso_hom _ _

@[simp] theorem descIso_inv_app (g : T' ⟶ T) (X : Obj F T) :
    (descIso η g).inv.app X =
      (η.naturality (lift g X.base).op.toLoc).inv.toNatTrans.app X.fiber := by
  unfold descIso
  exact η.naturalityObjIso_inv _ _

/-- The comparison agrees with that on the slice for every representative
of the base change, including non-definitional factorizations. -/
@[reassoc] theorem descApp_map_ιNatIso_hom_app {a : T ⟶ S} {b : T' ⟶ S}
    (φ : Over.mk b ⟶ Over.mk a) (x : F.obj (.mk (op (Over.mk a)))) :
    (descApp η T').map ((ιNatIso F φ).hom.app x) ≫
      (descIso η φ.left).hom.app ((ι F a).obj x) =
    (η.naturality φ.op.toLoc).hom.toNatTrans.app x := by
  obtain ⟨g, hg, rfl⟩ : ∃ (g : T' ⟶ T) (hg : g ≫ a = b), φ = Over.homMk g hg :=
    ⟨φ.left, Over.w φ, by ext; rfl⟩
  subst b
  change (descApp η T').map ((ιNatIso F (lift g a)).hom.app x) ≫ _ = _
  erw [ιNatIso_lift_hom_app, Functor.map_id, Category.id_comp, descIso_hom_app]
  rfl

/-- The identity comparison on a summand is the identity law on the slice. -/
private theorem descIso_hom_app_comp_mapId_hom_app (a : T ⟶ S) (x : F.obj (.mk (op (Over.mk a)))) :
    (descIso η (𝟙 T)).hom.app ((ι F a).obj x) ≫
      (G.mapId (.mk (op T))).hom.toNatTrans.app ((descApp η T).obj ((ι F a).obj x)) =
      (descApp η T).map ((F.sigmaOver.mapId (.mk (op T))).hom.toNatTrans.app
        ((ι F a).obj x)) := by
  have H := ιNatIso_hom_app_comp_mapId_hom_app (F := F) a x
  have H' := η.naturality_id'_hom_app_comp_mapId'_hom_app
    (𝟙 (.mk (op (Over.mk a)))) rfl x
  rw [mapId'_eq_mapId, mapId'_eq_mapId] at H'
  erw [comp_mapId_eq_mapId', mapId'_eq_mapId] at H H'
  erw [← cancel_epi ((descApp η T).map ((ιNatIso F (𝟙 (Over.mk a))).hom.app x))]
  erw [descApp_map_ιNatIso_hom_app_assoc, ← Functor.map_comp, H,
    descFunctor_map_ι]
  exact H'

/-- The composition comparison is compatible with the total pullback functors. -/
private theorem descIso_hom_app_comp_mapComp_hom_app (f : T' ⟶ T) (g : T'' ⟶ T') (a : T ⟶ S)
    (x : F.obj (.mk (op (Over.mk a)))) :
    (descIso η (g ≫ f)).hom.app ((ι F a).obj x) ≫
        (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((descApp η T).obj ((ι F a).obj x)) =
      (descApp η T'').map ((F.sigmaOver.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        ((ι F a).obj x)) ≫
        (descIso η g).hom.app ((map F f).obj ((ι F a).obj x)) ≫
          (G.map g.op.toLoc).toFunctor.map ((descIso η f).hom.app ((ι F a).obj x)) := by
  let φ := lift f a
  let ψ := lift g (f ≫ a)
  have H := ιNatIso_hom_app_comp_mapComp_hom_app (F := F) φ ψ x
  have H' := η.naturality_comp_hom_app φ.op.toLoc ψ.op.toLoc x
  erw [comp_mapComp_eq_mapComp', mapComp'_eq_mapComp] at H H'
  erw [ιNatIso_lift_hom_app, ιNatIso_lift_hom_app, Functor.map_id, Category.id_comp,
    Category.comp_id] at H
  erw [← cancel_epi ((descApp η T'').map ((ιNatIso F (ψ ≫ φ)).hom.app x))]
  erw [descApp_map_ιNatIso_hom_app_assoc, ← Functor.map_comp_assoc, H, descFunctor_map_ι,
    descIso_hom_app, descIso_hom_app, H']
  erw [Category.assoc, Category.assoc, Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
    Category.comp_id]
  rfl

/-- A transformation into the restriction of `G` assembles into a
transformation from the total family into `G`. -/
-- Expose the component objects for the naturality equations below.
@[expose] def desc : F.sigmaOver ⟶ G :=
  StrongTrans.ofComponents (F := F.sigmaOver) (H := G)
    (fun i ↦ descApp η i.as.unop) (fun f ↦ descIso η f.as.unop)
    (by intro _ x; exact descIso_hom_app_comp_mapId_hom_app η x.base x.fiber)
    (by intro _ _ _ f g x
        exact descIso_hom_app_comp_mapComp_hom_app η f.as.unop g.as.unop x.base x.fiber)

@[simp] theorem desc_app_toFunctor (i : LocallyDiscrete Cᵒᵖ) :
    ((desc η).app i).toFunctor =
      descFunctor (F := F) (T := i.as.unop)
        (fun a ↦ (η.app (.mk (op (Over.mk a)))).toFunctor) := by rfl

@[simp] theorem desc_naturality_hom_app {i j : LocallyDiscrete Cᵒᵖ}
    (f : i ⟶ j) (X : Obj F i.as.unop) :
    ((desc η).naturality f).hom.toNatTrans.app X =
      (η.naturality (lift f.as.unop X.base).op.toLoc).hom.toNatTrans.app X.fiber := by
  exact descIso_hom_app η f.as.unop X

@[simp] theorem desc_naturality_inv_app {i j : LocallyDiscrete Cᵒᵖ}
    (f : i ⟶ j) (X : Obj F i.as.unop) :
    ((desc η).naturality f).inv.toNatTrans.app X =
      (η.naturality (lift f.as.unop X.base).op.toLoc).inv.toNatTrans.app X.fiber := by
  exact descIso_inv_app η f.as.unop X

section

variable {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}} (η : F ⟶ G)
    {i j : LocallyDiscrete Cᵒᵖ} (a : i ⟶ j) (p : Obj F i.as.unop)

local notation "A" => desc (G := G.sigmaOver) (η ≫ ιStrongTrans G)

/-- The comparison on a summand is the image of the comparison on the slice. -/
theorem desc_comp_ιStrongTrans_naturality_hom_app :
    ((A).naturality a).hom.toNatTrans.app p =
      (ι G (a.as.unop ≫ p.base)).map
        ((η.naturality (lift a.as.unop p.base).op.toLoc).hom.toNatTrans.app p.fiber) := by
  erw [desc_naturality_hom_app, StrongTrans.comp_naturality_hom_app,
    ιStrongTrans_naturality_hom_toNatTrans_app, ιNatIso_lift_hom_app, Category.comp_id]
  rfl

/-- The inverse comparison on a summand is the image of the inverse on the slice. -/
theorem desc_comp_ιStrongTrans_naturality_inv_app :
    ((A).naturality a).inv.toNatTrans.app p =
      (ι G (a.as.unop ≫ p.base)).map
        ((η.naturality (lift a.as.unop p.base).op.toLoc).inv.toNatTrans.app p.fiber) := by
  have h : (A).naturalityObjIso a p = (ι G (a.as.unop ≫ p.base)).mapIso
      (η.naturalityObjIso (lift a.as.unop p.base).op.toLoc p.fiber) := by
    apply Iso.ext
    erw [Functor.mapIso_hom, StrongTrans.naturalityObjIso_hom, StrongTrans.naturalityObjIso_hom]
    exact desc_comp_ιStrongTrans_naturality_hom_app η a p
  erw [← StrongTrans.naturalityObjIso_inv, h, Functor.mapIso_inv, StrongTrans.naturalityObjIso_inv]

end

/-- Restricting the assembled transformation along the inclusion of the slice
recovers the original transformation, compatibly with all base changes. -/
def ιStrongTransCompDescIso :
    ιStrongTrans F ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (desc η) ≅ η :=
  StrongTrans.isoMk (fun i ↦ Cat.Hom.isoMk (@ιCompDescFunctorIso _ _ S F i.as.unop.left
    _ (G.obj (.mk (op i.as.unop.left))).str
    (fun a ↦ (η.app (.mk (op (Over.mk a)))).toFunctor) i.as.unop.hom)) (by
      intro i j f
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        StrongTrans.comp_naturality_hom_app]
      erw [ιCompDescFunctorIso_hom_app, ιCompDescFunctorIso_hom_app, Functor.map_id,
        Category.id_comp, Category.comp_id]
      exact (descApp_map_ιNatIso_hom_app η f.as.unop x).symm)

@[simp] theorem ιStrongTransCompDescIso_hom_app (i : LocallyDiscrete (Over S)ᵒᵖ) (x : F.obj i) :
    ((ιStrongTransCompDescIso η).hom.as.app i).toNatTrans.app x =
      𝟙 ((η.app i).toFunctor.obj x) := by
  unfold ιStrongTransCompDescIso
  erw [StrongTrans.isoMk_hom_as_app _ _, ιCompDescFunctorIso_hom_app]
  rfl

@[simp] theorem ιStrongTransCompDescIso_inv_app (i : LocallyDiscrete (Over S)ᵒᵖ) (x : F.obj i) :
    ((ιStrongTransCompDescIso η).inv.as.app i).toNatTrans.app x =
      𝟙 ((η.app i).toFunctor.obj x) := by
  unfold ιStrongTransCompDescIso
  erw [StrongTrans.isoMk_inv_as_app _ _, ιCompDescFunctorIso_inv_app]
  rfl

section Uniqueness

variable (q : F.sigmaOver ⟶ G)
  (e : ιStrongTrans F ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ η)

/-- An isomorphism on the slice determines a comparison with the assembled
transformation, compatible with base change on the entire category. -/
def descUniq : q ≅ desc η :=
  StrongTrans.isoMk (fun i ↦ Cat.Hom.isoMk (@descFunctorUniq _ _ S F i.as.unop
    _ (G.obj i).str (fun a ↦ (η.app (.mk (op (Over.mk a)))).toFunctor)
    (q.app i).toFunctor (fun a ↦ Cat.Hom.toNatIso
      (StrongTrans.isoApp e (.mk (op (Over.mk a))))))) (by
      intro i j f
      ext X
      have h := congrArg (fun m ↦ m.toNatTrans.app X.fiber)
        (e.hom.as.naturality (lift f.as.unop X.base).op.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        StrongTrans.comp_naturality_hom_app] at h ⊢
      erw [ιStrongTrans_naturality_hom_toNatTrans_app, ιNatIso_lift_hom_app,
        Functor.map_id, Category.id_comp] at h
      erw [descFunctorUniq_hom_app, descFunctorUniq_hom_app, desc_naturality_hom_app]
      erw [Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom, Cat.Hom.toNatIso_hom,
        StrongTrans.isoApp_hom]
      exact h)

@[simp] theorem descUniq_hom_app (i : LocallyDiscrete Cᵒᵖ) (X : Obj F i.as.unop) :
    ((descUniq η q e).hom.as.app i).toNatTrans.app X =
      (e.hom.as.app (.mk (op (Over.mk X.base)))).toNatTrans.app X.fiber := by
  unfold descUniq
  erw [StrongTrans.isoMk_hom_as_app _ _, descFunctorUniq_hom_app]
  erw [Cat.Hom.toNatIso_hom, StrongTrans.isoApp_hom]

@[simp] theorem descUniq_inv_app (i : LocallyDiscrete Cᵒᵖ) (X : Obj F i.as.unop) :
    ((descUniq η q e).inv.as.app i).toNatTrans.app X =
      (e.inv.as.app (.mk (op (Over.mk X.base)))).toNatTrans.app X.fiber := by
  unfold descUniq
  erw [StrongTrans.isoMk_inv_as_app _ _, descFunctorUniq_inv_app]
  erw [Cat.Hom.toNatIso_inv, StrongTrans.isoApp_inv]

end Uniqueness

instance faithful_desc_app (i : LocallyDiscrete Cᵒᵖ)
    [h : ∀ a : i.as.unop ⟶ S, (η.app (.mk (op (Over.mk a)))).toFunctor.Faithful] :
    ((desc η).app i).toFunctor.Faithful := by
  rw [desc_app_toFunctor]
  exact @faithful_descFunctor _ _ _ _ _ _ _ _ h

/-- Fullness on the slice descends precisely when the image detects the base map. -/
theorem full_desc_app_iff (i : LocallyDiscrete Cᵒᵖ)
    [h : ∀ a : i.as.unop ⟶ S, (η.app (.mk (op (Over.mk a)))).toFunctor.Full] :
    ((desc η).app i).toFunctor.Full ↔
      ∀ a b : i.as.unop ⟶ S, ∀ x y,
        ((η.app (.mk (op (Over.mk a)))).toFunctor.obj x ⟶
          (η.app (.mk (op (Over.mk b)))).toFunctor.obj y) → a = b := by
  rw [desc_app_toFunctor]
  exact @full_descFunctor_iff _ _ _ _ _ _ _ _ h

end CategoryTheory.Pseudofunctor.sigmaOver
