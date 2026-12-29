/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Functor.SigmaOver.Desc
public import QPainleve.CategoryTheory.Bicategory.Cat

/-! # Equivalences of families indexed by maps into a fixed object -/

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.sigmaOver

variable {C : Type u} [Category.{v} C] {S : C}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', max v u'}}
    (η : F ⟶ G)
    (R : ∀ i, G.obj i ⥤ F.obj i)
    (unit : ∀ i, 𝟭 _ ≅ (η.app i).toFunctor ⋙ R i)
    (counit : ∀ i, R i ⋙ (η.app i).toFunctor ≅ 𝟭 _)
    (triangle : ∀ i x, (η.app i).toFunctor.map ((unit i).hom.app x) ≫
      (counit i).hom.app ((η.app i).toFunctor.obj x) = 𝟙 _)

local notation "A" => desc (G := G.sigmaOver) (η ≫ ιStrongTrans G)
section

variable {i j : LocallyDiscrete Cᵒᵖ} (a : i ⟶ j) (p : Obj F i.as.unop)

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

/-- Apply a family of functors summand by summand. -/
abbrev assemble {H K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (q : ∀ i, H.obj i ⥤ K.obj i) (T : C) : Obj H T ⥤ Obj K T :=
  descFunctor fun a ↦ q (.mk (op (Over.mk a))) ⋙ ι K a

local notation "L" => assemble (H := F) (K := G) (fun i ↦ Cat.Hom.toFunctor (StrongTrans.app η i))
local notation "B" => assemble (H := G) (K := F) R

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

local notation "Q" => fun i ↦ Cat.Hom.toFunctor (StrongTrans.app η i)

/-- Assemble component equivalences over the slice, retaining the chosen inverse
on each summand. Its pullback comparisons are mates of those of the forward map. -/
def equivalenceMk : Bicategory.Equivalence F.sigmaOver G.sigmaOver :=
  (A).equivalenceMk
    (fun i ↦ (B i.as.unop).toCatHom)
    (fun i ↦ Cat.Hom.isoMk ((assembleCompIso Q R (fun j ↦ (unit j).symm) i.as.unop).symm))
    (fun i ↦ Cat.Hom.isoMk (assembleCompIso R Q counit i.as.unop))
    (fun i ↦ by
      apply Cat.leftZigzagIso_isoMk_eq
      intro x
      have h := congrArg (ι G x.base).map (triangle (.mk (op (Over.mk x.base))) x.fiber)
      rw [Functor.map_comp, Functor.map_id] at h
      erw [Iso.symm_hom, assembleCompIso_inv_app, assembleCompIso_hom_app]
      change (L i.as.unop).map ((ι F x.base).map ((unit _).hom.app x.fiber)) ≫
        (ι G x.base).map ((counit _).hom.app _) = 𝟙 _
      unfold assemble
      erw [descFunctor_map_ι, Functor.comp_map]
      exact h)

@[simp] theorem equivalenceMk_hom :
    (equivalenceMk η R unit counit triangle).hom = A := by rfl

@[simp] theorem equivalenceMk_inv_app_toFunctor (i) :
    ((equivalenceMk η R unit counit triangle).inv.app i).toFunctor =
      descFunctor (F := G) (T := i.as.unop) fun a ↦
        R (.mk (op (Over.mk a))) ⋙ ι F a := by rfl

/-- The inverse comparison is the inverse mate of the forward comparison. -/
theorem equivalenceMk_inv_naturality {i j : LocallyDiscrete Cᵒᵖ} (a : i ⟶ j) :
    (equivalenceMk η R unit counit triangle).inv.naturality a =
      let e := equivalenceMk η R unit counit triangle
      let d := fun k ↦ Bicategory.Equivalence.mk (e.hom.app k) (e.inv.app k)
        (StrongTrans.isoApp e.unit k) (StrongTrans.isoApp e.counit k) (by
          apply Iso.ext
          have h := congrArg Iso.hom e.left_triangle
          rw [leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom] at h
          erw [leftZigzagIso_hom, Iso.trans_hom, Iso.symm_hom, StrongTrans.isoApp_hom,
            StrongTrans.isoApp_hom]
          exact (StrongTrans.left_triangle_iff_components _ _).mp h k)
      ((d i).mateIsoEquiv (d j) (e.hom.naturality a)).symm := by
  dsimp only
  apply Iso.ext
  ext p
  unfold equivalenceMk
  erw [StrongTrans.equivalenceMk_inv_naturality, Iso.symm_hom,
    Cat.mateIsoEquiv_inv_app, Iso.symm_hom, Cat.mateIsoEquiv_inv_app]
  erw [StrongTrans.isoApp_inv, StrongTrans.isoApp_inv]
  rfl

@[simp] theorem equivalenceMk_unit_hom_app (i : LocallyDiscrete Cᵒᵖ) (x : Obj F i.as.unop) :
    ((equivalenceMk η R unit counit triangle).unit.hom.as.app i).toNatTrans.app x =
      (ι F x.base).map ((unit (.mk (op (Over.mk x.base)))).hom.app x.fiber) ≫
        eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          equivalenceMk_hom, equivalenceMk_inv_app_toFunctor]; rfl) := by
  erw [eqToHom_refl, Category.comp_id]
  exact assembleCompIso_inv_app Q R (fun j ↦ (unit j).symm) _ x

@[simp] theorem equivalenceMk_unit_inv_app (i : LocallyDiscrete Cᵒᵖ) (x : Obj F i.as.unop) :
    ((equivalenceMk η R unit counit triangle).unit.inv.as.app i).toNatTrans.app x =
      eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          equivalenceMk_hom, equivalenceMk_inv_app_toFunctor]) ≫
        (ι F x.base).map ((unit (.mk (op (Over.mk x.base)))).inv.app x.fiber) := by
  erw [eqToHom_refl, Category.id_comp]
  exact assembleCompIso_hom_app Q R (fun j ↦ (unit j).symm) _ x

@[simp] theorem equivalenceMk_counit_hom_app (i : LocallyDiscrete Cᵒᵖ) (x : Obj G i.as.unop) :
    ((equivalenceMk η R unit counit triangle).counit.hom.as.app i).toNatTrans.app x =
      eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          equivalenceMk_hom, equivalenceMk_inv_app_toFunctor]) ≫
        (ι G x.base).map ((counit (.mk (op (Over.mk x.base)))).hom.app x.fiber) := by
  erw [eqToHom_refl, Category.id_comp]
  exact assembleCompIso_hom_app R Q counit _ x

@[simp] theorem equivalenceMk_counit_inv_app (i : LocallyDiscrete Cᵒᵖ) (x : Obj G i.as.unop) :
    ((equivalenceMk η R unit counit triangle).counit.inv.as.app i).toNatTrans.app x =
      (ι G x.base).map ((counit (.mk (op (Over.mk x.base)))).inv.app x.fiber) ≫
        eqToHom (by erw [StrongTrans.comp_app, Cat.Hom.comp_toFunctor, Functor.comp_obj,
          equivalenceMk_hom, equivalenceMk_inv_app_toFunctor]; rfl) := by
  erw [eqToHom_refl, Category.comp_id]
  exact assembleCompIso_inv_app R Q counit _ x

end CategoryTheory.Pseudofunctor.sigmaOver
