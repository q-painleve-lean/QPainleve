/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Tensor
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Gluing units for line bundle trivializations

In a commutative square of schemes, two side trivializations of a module pull back to
trivializations on the overlap. Their comparison is multiplication by a global unit.
The gluing compatibility criterion describes how rescaling the side trivializations
affects this comparison. Tensor product of trivializations multiplies the
overlap units.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- A Picard class in the kernels of both pullbacks has a representative with a
trivialization along each morphism. -/
theorem exists_trivialized_representative {X Y Z : Scheme.{u}} {f : Y ⟶ X} {i : Z ⟶ X}
    (a : ((pullbackHom f).ker ⊓ (pullbackHom i).ker :
      Subgroup (LineBundleClass X))) :
    ∃ L : InvertibleSheaf X, Nonempty ((Scheme.Modules.pullback f).obj L.obj ≅ 𝟙_ Y.Modules) ∧
      Nonempty ((Scheme.Modules.pullback i).obj L.obj ≅ 𝟙_ Z.Modules) ∧ mk L = a.val := by
  obtain ⟨L, hL⟩ := mk_surjective a.val
  have hf : pullback f a.val = 1 := by
    simpa only [pullbackHom_apply] using
      MonoidHom.mem_ker.mp (a.property.1 : a.val ∈ (pullbackHom f).ker)
  have hi : pullback i a.val = 1 := by
    simpa only [pullbackHom_apply] using
      MonoidHom.mem_ker.mp (a.property.2 : a.val ∈ (pullbackHom i).ker)
  rw [← hL, pullback_mk, mk_eq_one_iff] at hf hi
  exact ⟨L, hf, hi, hL⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Modules

/-- Multiplication by a global function on the first tensor factor is multiplication
by the same function on the tensor product. -/
private theorem globalSectionsSmul_whiskerRight {X : Scheme.{u}} (M N : X.Modules)
    (r : Γ(X, ⊤)) : globalSectionsSmul M r ▷ N = globalSectionsSmul (M ⊗ N) r := by
  apply TauCeti.SheafOfModules.tensor_hom_ext
  ext V : 1
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' (R := Γ(X, V.unop)) (R₂ := Γ(X, V.unop)) (M := Γ(M, V.unop))
    (N := Γ(N, V.unop)) (P₂ := Γ(M ⊗ N, V.unop)) fun x y ↦ ?_
  let F := SheafOfModules.forget X.ringCatSheaf
  let m := ((Functor.LaxMonoidal.μ F M N).app V).hom
  have hs (A : X.Modules) (z : Γ(A, V.unop)) :
      (globalSectionsSmul A r).app V.unop z = X.presheaf.map V.unop.leTop.op r • z := by
    rw [globalSectionsSmul_app]
    exact A.smul_apply _ _
  -- Evaluate both sides on the image of `x ⊗ₜ y` under the tensor map of sections.
  change (globalSectionsSmul M r ▷ N).app V.unop (m (x ⊗ₜ[Γ(X, V.unop)] y)) =
    (globalSectionsSmul (M ⊗ N) r).app V.unop (m (x ⊗ₜ[Γ(X, V.unop)] y))
  refine (congrArg (fun p ↦ p.app V (x ⊗ₜ[Γ(X, V.unop)] y))
    (Functor.LaxMonoidal.μ_natural_left F (globalSectionsSmul M r) N)).symm.trans ?_
  refine Eq.trans ?_ (hs _ _).symm
  refine (congrArg (fun z ↦ m (z ⊗ₜ[Γ(X, V.unop)] y)) (hs M x)).trans ?_
  exact (congrArg m (TensorProduct.smul_tmul' (R := Γ(X, V.unop)) _ x y).symm).trans
    (m.map_smul _ _)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {P Y Z : Scheme.{u}}

/-- The change in an overlap unit under rescaling of the two trivializations. -/
def lineGluingCoboundary (j : P ⟶ Y) (g : P ⟶ Z) :
    (Γ(Y, ⊤)ˣ × Γ(Z, ⊤)ˣ) →* Γ(P, ⊤)ˣ :=
  ((Units.map j.appTop.hom.toMonoidHom).comp (MonoidHom.fst _ _)) /
    ((Units.map g.appTop.hom.toMonoidHom).comp (MonoidHom.snd _ _))

@[simp]
theorem lineGluingCoboundary_apply (j : P ⟶ Y) (g : P ⟶ Z)
    (u : Γ(Y, ⊤)ˣ) (v : Γ(Z, ⊤)ˣ) :
    j.lineGluingCoboundary g (u, v) =
      Units.map j.appTop.hom.toMonoidHom u / Units.map g.appTop.hom.toMonoidHom v :=
  (rfl)

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.CommSq

variable {P Y Z X : Scheme.{u}} {j : P ⟶ Y} {g : P ⟶ Z} {f : Y ⟶ X} {i : Z ⟶ X}
  (h : CommSq j g f i)

private abbrev leftFrame {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) :
    (pullback (j ≫ f)).obj M ≅ 𝟙_ P.Modules :=
  ((pullbackComp j f).app M).symm ≪≫ (pullback j).mapIso e ≪≫ pullbackObjUnitIso j

private abbrev rightFrame {M : X.Modules} (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) :
    (pullback (j ≫ f)).obj M ≅ 𝟙_ P.Modules :=
  ((pullbackComp g i ≪≫ pullbackCongr h.w.symm).app M).symm ≪≫
    (pullback g).mapIso d ≪≫ pullbackObjUnitIso g

/-- The unit taking the right trivialization to the left trivialization on the overlap. -/
def lineGluingUnit {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules)
    (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) : Γ(P, ⊤)ˣ :=
  (unitsGlobalSectionsMulEquivAut (𝟙_ P.Modules)).symm
    (Aut.of ((h.rightFrame d).symm ≪≫ leftFrame (j := j) e))

/-- A trivialization on one side of a commutative square induces a trivialization
of the iterated pullback along the other side. -/
@[simps! hom]
def pullbackTrivialization {M : X.Modules} (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) :
    (pullback j).obj ((pullback f).obj M) ≅ 𝟙_ P.Modules :=
  (pullbackComp j f).app M ≪≫ (pullbackCongr h.w).app M ≪≫
    ((pullbackComp g i).app M).symm ≪≫ (pullback g).mapIso d ≪≫ pullbackObjUnitIso g

private theorem leftFrame_eq_rightFrame {M : X.Modules}
    (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) :
    (leftFrame (j := j) e).hom =
      (h.rightFrame d).hom ≫ globalSectionsSmul (𝟙_ P.Modules) (h.lineGluingUnit e d) := by
  rw [lineGluingUnit, globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  exact ((h.rightFrame d).hom_inv_id_assoc (leftFrame (j := j) e).hom).symm

/-- The left trivialization on the overlap is the right one followed by multiplication
by the gluing unit. -/
theorem lineGluingUnit_spec {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules)
    (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) :
    (pullbackComp j f).inv.app M ≫ (pullback j).map e.hom ≫ (pullbackObjUnitIso j).hom =
      (pullbackCongr h.w.symm).inv.app M ≫ (pullbackComp g i).inv.app M ≫
        (pullback g).map d.hom ≫ (pullbackObjUnitIso g).hom ≫
          globalSectionsSmul (𝟙_ P.Modules) (h.lineGluingUnit e d : Γ(P, ⊤)) := by
  simpa only [leftFrame, rightFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Iso.trans_inv, NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] using
    h.leftFrame_eq_rightFrame e d

/-- A unit is the gluing unit precisely when its multiplication converts the right
trivialization on the overlap to the left trivialization. -/
theorem lineGluingUnit_eq_iff {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules)
    (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) (a : Γ(P, ⊤)ˣ) :
    h.lineGluingUnit e d = a ↔
      (pullbackComp j f).inv.app M ≫ (pullback j).map e.hom ≫ (pullbackObjUnitIso j).hom =
        (pullbackCongr h.w.symm).inv.app M ≫ (pullbackComp g i).inv.app M ≫
          (pullback g).map d.hom ≫ (pullbackObjUnitIso g).hom ≫
            globalSectionsSmul (𝟙_ P.Modules) (a : Γ(P, ⊤)) := by
  constructor
  · rintro rfl
    exact h.lineGluingUnit_spec e d
  · intro ha
    apply Units.ext
    apply (globalSectionsAction_bijective (𝟙_ P.Modules)).injective
    have hw := (h.lineGluingUnit_spec e d).symm.trans ha
    -- The common prefix is the right trivialization and therefore cancels.
    have hw' : (h.rightFrame d).hom ≫ globalSectionsSmul (𝟙_ P.Modules) (h.lineGluingUnit e d) =
        (h.rightFrame d).hom ≫ globalSectionsSmul (𝟙_ P.Modules) a := by
      simpa only [rightFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.trans_inv,
        NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] using hw
    simp only [globalSectionsAction_apply]
    exact congrArg End.of ((cancel_epi (h.rightFrame d).hom).mp hw')

open Functor.OplaxMonoidal in
private theorem leftFrame_tensor {M N : X.Modules}
    (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) (e' : (pullback f).obj N ≅ 𝟙_ Y.Modules) :
    (leftFrame (j := j) (pullbackTensorTrivialization f e e')).hom =
      δ (pullback (j ≫ f)) M N ≫
        ((leftFrame (j := j) e).hom ⊗ₘ (leftFrame (j := j) e').hom) ≫ (λ_ _).hom := by
  simp only [leftFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    pullbackTensorTrivialization_hom]
  rw [Functor.map_comp, Category.assoc, pullback_tensorFrame, pullback_comp_δ]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc]

open Functor.OplaxMonoidal in
private theorem rightFrame_tensor {M N : X.Modules}
    (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) (d' : (pullback i).obj N ≅ 𝟙_ Z.Modules) :
    (h.rightFrame (pullbackTensorTrivialization i d d')).hom =
      δ (pullback (j ≫ f)) M N ≫
        ((h.rightFrame d).hom ⊗ₘ (h.rightFrame d').hom) ≫ (λ_ _).hom := by
  simp only [rightFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.trans_inv,
    NatTrans.comp_app, Functor.mapIso_hom, Category.assoc]
  -- First tensor the two frames over `g ≫ i`, then transport to `j ≫ f`.
  have ht := leftFrame_tensor (j := g) d d'
  simp only [leftFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom] at ht
  have hc {a b : P ⟶ X} (hab : a = b) :
      (pullbackCongr hab.symm).inv = (pullbackCongr hab).hom := by
    subst b
    rfl
  rw [hc h.w, ht, pullbackCongr_hom_app_comp_δ_assoc]
  simp only [tensorHom_comp_tensorHom_assoc]

/-- Tensoring the side trivializations multiplies their gluing units on the overlap. -/
theorem lineGluingUnit_tensor {M N : X.Modules}
    (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) (d : (pullback i).obj M ≅ 𝟙_ Z.Modules)
    (e' : (pullback f).obj N ≅ 𝟙_ Y.Modules) (d' : (pullback i).obj N ≅ 𝟙_ Z.Modules) :
    h.lineGluingUnit (pullbackTensorTrivialization f e e') (pullbackTensorTrivialization i d d') =
      h.lineGluingUnit e d * h.lineGluingUnit e' d' := by
  apply (h.lineGluingUnit_eq_iff ..).mpr
  simp only [← Category.assoc]
  -- Use the frames so that both overlap trivializations have the same source.
  exact (show
    (leftFrame (j := j) (pullbackTensorTrivialization f e e')).hom =
      (h.rightFrame (pullbackTensorTrivialization i d d')).hom ≫
        globalSectionsSmul (𝟙_ P.Modules) ↑(h.lineGluingUnit e d * h.lineGluingUnit e' d') from by
    rw [leftFrame_tensor, rightFrame_tensor, h.leftFrame_eq_rightFrame e d,
      h.leftFrame_eq_rightFrame e' d', ← tensorHom_comp_tensorHom]
    -- Use the unitor calculation from
    -- `Scheme.Hom.pushforward_map_globalSectionsSmul_tensorHom_mul` in Tau Ceti.
    have hs (a b : Γ(P, ⊤)) :
        (globalSectionsSmul (𝟙_ P.Modules) a ⊗ₘ globalSectionsSmul (𝟙_ P.Modules) b) ≫
            (λ_ _).hom =
          (λ_ (𝟙_ P.Modules)).hom ≫ globalSectionsSmul (𝟙_ P.Modules) (a * b) := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
        ← Category.assoc, unitors_equal,
        rightUnitor_naturality, Category.assoc, ← unitors_equal, mul_comm, globalSectionsSmul_mul]
    simp only [Category.assoc, Units.val_mul, hs])

section Relative

variable {L M K : X.Modules}

private abbrev rightComparison
    (b : (pullback i).obj L ≅ (pullback i).obj M) :
    (pullback (j ≫ f)).obj L ≅ (pullback (j ≫ f)).obj M :=
  ((pullbackComp g i ≪≫ pullbackCongr h.w.symm).app L).symm ≪≫
    (pullback g).mapIso b ≪≫ (pullbackComp g i ≪≫ pullbackCongr h.w.symm).app M

@[reassoc]
private theorem rightFrame_tensorRight
    (b : (pullback i).obj L ≅ (pullback i).obj M) (e : M ⊗ K ≅ 𝟙_ X.Modules) :
    (h.rightFrame (pullbackTensorRightTrivialization i b e)).hom =
      (pullbackTensorRightTrivialization (j ≫ f) (h.rightComparison b) e).hom := by
  have heq {p q : P ⟶ X} (hpq : p = q) :
      (pullbackCongr hpq).inv = (pullbackCongr hpq.symm).hom := by
    subst q
    rfl
  rw [show (h.rightFrame (pullbackTensorRightTrivialization i b e)).hom =
      (pullbackCongr h.w.symm).inv.app (L ⊗ K) ≫
        ((pullbackComp g i).inv.app (L ⊗ K) ≫
          (pullback g).map (pullbackTensorRightTrivialization i b e).hom ≫
            (pullbackObjUnitIso g).hom) from by
    simp [rightFrame]]
  rw [pullbackTensorRightTrivialization_comp_hom, heq,
    pullbackTensorRightTrivialization_congr_hom]
  congr 2

open Functor.OplaxMonoidal in
/-- The gluing unit of a tensor difference is the scalar comparing the two side
isomorphisms after transport to the overlap. -/
theorem lineGluingUnit_tensorRightTrivialization
    (a : (pullback f).obj L ≅ (pullback f).obj M)
    (b : (pullback i).obj L ≅ (pullback i).obj M)
    (e : M ⊗ K ≅ 𝟙_ X.Modules) (u : Γ(P, ⊤)ˣ) :
    h.lineGluingUnit (pullbackTensorRightTrivialization f a e)
        (pullbackTensorRightTrivialization i b e) = u ↔
      let c := pullbackComp g i ≪≫ pullbackCongr h.w.symm
      (pullbackComp j f).inv.app L ≫ (pullback j).map a.hom ≫ (pullbackComp j f).hom.app M =
        c.inv.app L ≫ (pullback g).map b.hom ≫ c.hom.app M ≫
          globalSectionsSmul ((pullback (j ≫ f)).obj M) u := by
  rw [h.lineGluingUnit_eq_iff]
  -- Express both sides in the pullback along the common composite.
  have hl := pullbackTensorRightTrivialization_comp_hom j f a e
  have hr := h.rightFrame_tensorRight_assoc b e (globalSectionsSmul (𝟙_ P.Modules) u)
  simp only [rightFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.trans_inv,
    NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] at hr
  rw [hl, hr]
  dsimp only
  let q := pullback (j ≫ f)
  simp only [pullbackTensorRightTrivialization_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.app_inv, Iso.app_hom, Iso.trans_inv, NatTrans.comp_app, Functor.mapIso_hom,
    Category.assoc]
  -- Move the scalar across the common evaluation and tensor comparisons.
  rw [← globalSectionsSmul_naturality (pullbackObjUnitIso (j ≫ f)).hom,
    ← globalSectionsSmul_naturality_assoc (q.map e.hom),
    ← globalSectionsSmul_naturality_assoc (inv (δ q M K)),
    ← globalSectionsSmul_whiskerRight, ← comp_whiskerRight_assoc]
  dsimp only [q]
  simp only [← Category.assoc, cancel_mono]
  simp only [Category.assoc, cancel_epi]
  let t : q.obj M ⊗ q.obj K ≅ 𝟙_ P.Modules :=
    (asIso (δ q M K)).symm ≪≫ q.mapIso e ≪≫ pullbackObjUnitIso (j ≫ f)
  let E := tensorRightEquivalenceOfIso (β_ (q.obj K) (q.obj M) ≪≫ t) t
  have hE : E.functor = tensorRight (q.obj K) := tensorRightEquivalenceOfIso_functor _ _
  have : (tensorRight (q.obj K)).Faithful := hE ▸ inferInstanceAs E.functor.Faithful
  exact (tensorRight (q.obj K)).map_injective.eq_iff

end Relative

private abbrev unitAut {W : Scheme.{u}} (u : Γ(W, ⊤)ˣ) :
    (𝟙_ W.Modules) ≅ (𝟙_ W.Modules) :=
  (unitsGlobalSectionsMulEquivAut (𝟙_ W.Modules) u).asIso

private theorem scalar_frame_transport {W T : Scheme.{u}} (p : T ⟶ W)
    {M N : W.Modules} (s : M ≅ 𝟙_ W.Modules) (t : N ≅ 𝟙_ W.Modules) (v : Γ(W, ⊤)ˣ) :
    (pullback p).mapIso (s ≪≫ unitAut v ≪≫ t.symm) =
      ((pullback p).mapIso s ≪≫ pullbackObjUnitIso p) ≪≫
        unitAut (Units.map p.appTop.hom.toMonoidHom v) ≪≫
          ((pullback p).mapIso t ≪≫ pullbackObjUnitIso p).symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
    Functor.map_comp, unitsGlobalSectionsMulEquivAut_apply_hom, pullback_map_globalSectionsSmul,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, Category.assoc,
    ← globalSectionsSmul_naturality_assoc, Iso.hom_inv_id_assoc]
  rfl

section Pullback

variable {P' Y' Z' X' : Scheme.{u}} {j' : P' ⟶ Y'} {g' : P' ⟶ Z'}
  {f' : Y' ⟶ X'} {i' : Z' ⟶ X'} {p : P' ⟶ P} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {x : X' ⟶ X}

private theorem pullbackComp_inv_app_map_frame_hom {A B C D : Scheme.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) {M : D.Modules}
    (e : (pullback c).obj M ≅ 𝟙_ C.Modules) :
    (pullbackComp a (b ≫ c)).inv.app M ≫
        (pullback a).map (leftFrame (j := b) e).hom ≫ (pullbackObjUnitIso a).hom =
      eqToHom (by rw [Category.assoc]) ≫ (leftFrame (j := a ≫ b) e).hom := by
  simp only [leftFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
  have hn := (pullbackComp a b).inv.naturality_assoc e.hom
    ((pullback a).map (pullbackObjUnitIso b).hom ≫ (pullbackObjUnitIso a).hom)
  simp only [Functor.comp_map] at hn
  rw [← hn, pullbackObjUnitIso_comp]

@[reassoc]
private theorem leftFrame_pullbackTrivialization
    (hf : CommSq f' y x f) (hj : CommSq j' p y j)
    {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) :
    (leftFrame (j := j') (hf.pullbackTrivialization e)).hom =
      (pullbackComp (j' ≫ f') x).hom.app M ≫
        eqToHom (by rw [Category.assoc, hf.w, ← Category.assoc, hj.w, Category.assoc]) ≫
        (pullbackComp p (j ≫ f)).inv.app M ≫
        (pullback p).map (leftFrame (j := j) e).hom ≫ (pullbackObjUnitIso p).hom := by
  rw [pullbackComp_inv_app_map_frame_hom]
  simp only [leftFrame, pullbackTrivialization, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc, eqToHom_trans_assoc]
  have hn := (pullbackComp j' y).inv.naturality_assoc e.hom
    ((pullback j').map (pullbackObjUnitIso y).hom ≫ (pullbackObjUnitIso j').hom)
  simp only [Functor.comp_map] at hn
  rw [← hn, pullbackObjUnitIso_comp]
  have ht (b c : P' ⟶ Y) (hbc : b = c) :
      (leftFrame (j := b) e).hom =
        eqToHom (by rw [hbc]) ≫ (leftFrame (j := c) e).hom := by
    subst c
    simp
  -- The source changes with the composite, so the frame comparison includes its transport.
  rw [show (pullbackComp (j' ≫ y) f).inv.app M ≫
      (pullback (j' ≫ y)).map e.hom ≫ (pullbackObjUnitIso (j' ≫ y)).hom =
      eqToHom (by rw [hj.w]) ≫ (pullbackComp (p ≫ j) f).inv.app M ≫
        (pullback (p ≫ j)).map e.hom ≫ (pullbackObjUnitIso (p ≫ j)).hom from ht _ _ hj.w]
  simp only [eqToHom_trans_assoc]

/-- In a commuting cube, the gluing unit of the induced trivializations is the pullback
of the original gluing unit along the map of overlaps. -/
theorem lineGluingUnit_pullback (h' : CommSq j' g' f' i') (hf : CommSq f' y x f)
    (hi : CommSq i' z x i) (hj : CommSq j' p y j) (hg : CommSq g' p z g)
    {M : X.Modules} (e : (pullback f).obj M ≅ 𝟙_ Y.Modules)
    (d : (pullback i).obj M ≅ 𝟙_ Z.Modules) :
    h'.lineGluingUnit (hf.pullbackTrivialization e) (hi.pullbackTrivialization d) =
      Units.map p.appTop.hom (h.lineGluingUnit e d) := by
  have hframe := congrArg ((pullback p).map · ≫ (pullbackObjUnitIso p).hom)
    (h.leftFrame_eq_rightFrame e d)
  rw [Functor.map_comp, Category.assoc, pullback_map_globalSectionsSmul,
    globalSectionsSmul_naturality] at hframe
  apply (h'.lineGluingUnit_eq_iff _ _ _).mpr
  have hleft := leftFrame_pullbackTrivialization hf hj e
  have hright := leftFrame_pullbackTrivialization_assoc hi hg d
    (globalSectionsSmul (𝟙_ P'.Modules)
      (p.appTop (h.lineGluingUnit e d : Γ(P, ⊤))))
  -- Both pulled-back frames use the comparison for the same composite to X.
  simp only [leftFrame, rightFrame, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.trans_inv,
    NatTrans.comp_app, Functor.mapIso_hom, Category.assoc] at hleft hright hframe
  have happ (a : Γ(P, ⊤)) : (p.appTop.hom : Γ(P, ⊤) →* Γ(P', ⊤)) a =
      p.appTop a := rfl
  simp only [Units.coe_map, happ]
  rw [hleft, hright]
  rw [hframe]
  have hcongr {A B : Scheme.{u}} {a b : A ⟶ B} (hab : a = b) :
      (pullbackCongr hab).inv = (pullbackCongr hab.symm).hom := by
    subst b
    rfl
  simp only [Functor.map_comp, Category.assoc, hcongr,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc, eqToHom_trans_assoc]

end Pullback

variable {M N : X.Modules}
  (e : (pullback f).obj M ≅ 𝟙_ Y.Modules) (d : (pullback i).obj M ≅ 𝟙_ Z.Modules)
  (e' : (pullback f).obj N ≅ 𝟙_ Y.Modules) (d' : (pullback i).obj N ≅ 𝟙_ Z.Modules)

/-- The isomorphisms obtained by rescaling the side trivializations agree on the overlap
exactly when the restricted units relate the two gluing units. -/
theorem lineGluingUnit_compatibility_iff (u : Γ(Y, ⊤)ˣ) (v : Γ(Z, ⊤)ˣ) :
    let a := e ≪≫ (unitsGlobalSectionsMulEquivAut (𝟙_ Y.Modules) u).asIso ≪≫ e'.symm
    let b := d ≪≫ (unitsGlobalSectionsMulEquivAut (𝟙_ Z.Modules) v).asIso ≪≫ d'.symm
    let c := pullbackComp g i ≪≫ pullbackCongr h.w.symm
    ((pullbackComp j f).app M).symm ≪≫ (pullback j).mapIso a ≪≫
        (pullbackComp j f).app N =
      (c.app M).symm ≪≫ (pullback g).mapIso b ≪≫ c.app N ↔
      Units.map j.appTop.hom.toMonoidHom u * h.lineGluingUnit e d =
        h.lineGluingUnit e' d' * Units.map g.appTop.hom.toMonoidHom v := by
  dsimp only
  rw [scalar_frame_transport, scalar_frame_transport]
  let F := leftFrame (j := j) e
  let F' := leftFrame (j := j) e'
  let G := h.rightFrame d
  let G' := h.rightFrame d'
  let U := unitAut (Units.map j.appTop.hom.toMonoidHom u)
  let V := unitAut (Units.map g.appTop.hom.toMonoidHom v)
  have hleft :
      ((pullbackComp j f).app M).symm ≪≫
          (((pullback j).mapIso e ≪≫ pullbackObjUnitIso j) ≪≫
            U ≪≫ ((pullback j).mapIso e' ≪≫ pullbackObjUnitIso j).symm) ≪≫
          (pullbackComp j f).app N = F ≪≫ U ≪≫ F'.symm := by
    simp only [F, F', Iso.trans_assoc, Iso.trans_symm]
    rfl
  have hright :
      ((pullbackComp g i ≪≫ pullbackCongr h.w.symm).app M).symm ≪≫
          (((pullback g).mapIso d ≪≫ pullbackObjUnitIso g) ≪≫
            V ≪≫ ((pullback g).mapIso d' ≪≫ pullbackObjUnitIso g).symm) ≪≫
          (pullbackComp g i ≪≫ pullbackCongr h.w.symm).app N = G ≪≫ V ≪≫ G'.symm := by
    simp only [G, G', Iso.trans_assoc, Iso.trans_symm]
    rfl
  rw [hleft, hright, Iso.ext_iff, ← cancel_mono F'.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hF : F.hom = G.hom ≫ globalSectionsSmul (𝟙_ P.Modules) (h.lineGluingUnit e d) :=
    h.leftFrame_eq_rightFrame e d
  have hF' : F'.hom = G'.hom ≫ globalSectionsSmul (𝟙_ P.Modules) (h.lineGluingUnit e' d') :=
    h.leftFrame_eq_rightFrame e' d'
  rw [hF, hF']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi, U, V,
    unitsGlobalSectionsMulEquivAut_apply_hom, ← globalSectionsSmul_mul, ← Units.val_mul]
  constructor
  · intro hs
    apply Units.ext
    apply (globalSectionsActionRingEquiv (𝟙_ P.Modules)).injective
    simpa only [globalSectionsActionRingEquiv_apply] using congrArg End.of hs
  · intro hs
    rw [hs]

end CategoryTheory.CommSq

namespace CategoryTheory.Iso

/-- In two chosen trivializations, an isomorphism is multiplication by a unit. -/
theorem exists_eq_trivialization_rescaling {W : Scheme.{u}} {A B : W.Modules}
    (c : A ≅ B) (s : A ≅ 𝟙_ W.Modules) (t : B ≅ 𝟙_ W.Modules) :
    ∃ u : Γ(W, ⊤)ˣ, c = s ≪≫ (unitsGlobalSectionsMulEquivAut (𝟙_ W.Modules) u).asIso ≪≫ t.symm := by
  let a : Aut (𝟙_ W.Modules) := Aut.of (s.symm ≪≫ c ≪≫ t)
  refine ⟨(unitsGlobalSectionsMulEquivAut (𝟙_ W.Modules)).symm a, ?_⟩
  simp only [MulEquiv.apply_symm_apply]
  have ha : a.asIso = s.symm ≪≫ c ≪≫ t := rfl
  rw [ha]
  simp [Iso.trans_assoc]

end CategoryTheory.Iso
