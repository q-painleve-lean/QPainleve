/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality
import TauCeti.CategoryTheory.Functor.Basic

/-! # Comparing iterated pullbacks of relative difference connections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

/-- Change the presentation of the shift and of the open complement of the poles.
The induced equivalence preserves the underlying bundles and their maps. -/
def equivOfEqOfComplEq {X : Scheme.{u}} {σ τ : X ⟶ X} {I J : X.IdealSheafData}
    (h : σ = τ) (e : I.support.compl = J.support.compl) :
    RelativeDifferenceConnection σ I ≌ RelativeDifferenceConnection τ J := by
  subst τ
  -- Keep the forward functor definitionally equal to enlargement so that
  -- pullback comparisons specialize directly when the shifts agree.
  exact (enlargeEquivOfComplEq σ e).changeFunctor
    (eqToIso (enlargeEquivOfComplEq_functor σ e))

/-- Changing the shift and pole presentation leaves the underlying bundle functor fixed. -/
@[simp] theorem equivOfEqOfComplEq_functor_comp_forget {X : Scheme.{u}} {σ τ : X ⟶ X}
    {I J : X.IdealSheafData} (h : σ = τ) (e : I.support.compl = J.support.compl) :
    (equivOfEqOfComplEq h e).functor ⋙ forget τ J = forget σ I := by
  subst τ
  simp only [equivOfEqOfComplEq, Equivalence.changeFunctor_functor, enlarge_comp_forget]

/-- Re-expressing the shift and pole complement keeps the underlying bundle. -/
@[simp] theorem equivOfEqOfComplEq_obj_sheaf {X : Scheme.{u}} {σ τ : X ⟶ X}
    {I J : X.IdealSheafData} (h : σ = τ) (e : I.support.compl = J.support.compl)
    (E : RelativeDifferenceConnection σ I) :
    ((equivOfEqOfComplEq h e).functor.obj E).sheaf = E.sheaf := by
  subst τ
  simp only [equivOfEqOfComplEq, Equivalence.changeFunctor_functor, enlarge_obj_sheaf]

/-- Re-expressing the shift and pole complement transports the original bundle map
along the identifications on source and target. -/
@[simp] theorem equivOfEqOfComplEq_map_hom {X : Scheme.{u}} {σ τ : X ⟶ X}
    {I J : X.IdealSheafData} (h : σ = τ) (e : I.support.compl = J.support.compl)
    {E F : RelativeDifferenceConnection σ I} (f : E ⟶ F) :
    ((equivOfEqOfComplEq h e).functor.map f).hom.hom =
      eqToHom (equivOfEqOfComplEq_obj_sheaf h e E) ≫ f.hom.hom ≫
        eqToHom (equivOfEqOfComplEq_obj_sheaf h e F).symm := by
  subst τ
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact enlarge_map_hom σ e.ge f

section

variable {X : Scheme.{u}} {σ τ : X ⟶ X} {I J : X.IdealSheafData}
    (h : σ = τ) (e : I.support.compl = J.support.compl)

/-- With no change of shift, the comparison recovers enlargement, including its
unit and counit. -/
theorem equivOfEqOfComplEq_rfl :
    equivOfEqOfComplEq (rfl : σ = σ) e = enlargeEquivOfComplEq σ e := by
  have aux {F : RelativeDifferenceConnection σ I ⥤ RelativeDifferenceConnection σ J}
      (w : (enlargeEquivOfComplEq σ e).functor = F) :
      (enlargeEquivOfComplEq σ e).changeFunctor (eqToIso w) = enlargeEquivOfComplEq σ e := by
    subst F
    exact Equivalence.changeFunctor_refl _
  exact aux (enlargeEquivOfComplEq_functor σ e)

@[simp] theorem equivOfEqOfComplEq_rfl_functor :
    (equivOfEqOfComplEq (rfl : σ = σ) e).functor = enlarge σ e.ge := (rfl)

@[simp] theorem equivOfEqOfComplEq_inverse :
    (equivOfEqOfComplEq h e).inverse = (equivOfEqOfComplEq h.symm e.symm).functor := by
  subst τ
  rw [equivOfEqOfComplEq_rfl, enlargeEquivOfComplEq_inverse]
  rfl

theorem equivOfEqOfComplEq_inverse_obj_sheaf (M : RelativeDifferenceConnection τ J) :
    ((equivOfEqOfComplEq h e).inverse.obj M).sheaf = M.sheaf := by
  rw [equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_obj_sheaf]

@[simp] theorem equivOfEqOfComplEq_inverse_map_hom
    {M N : RelativeDifferenceConnection τ J} (f : M ⟶ N) :
    ((equivOfEqOfComplEq h e).inverse.map f).hom.hom =
      eqToHom (equivOfEqOfComplEq_inverse_obj_sheaf h e M) ≫ f.hom.hom ≫
        eqToHom (equivOfEqOfComplEq_inverse_obj_sheaf h e N).symm := by
  generalize_proofs a b
  revert a b
  rw [equivOfEqOfComplEq_inverse]
  exact fun _ _ ↦ equivOfEqOfComplEq_map_hom h.symm e.symm f

-- Revert the sheaf equality before rewriting the equivalence: both endpoints
-- of the transport depend on the presentation of the comparison functor.
@[simp] theorem equivOfEqOfComplEq_unitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection σ I) :
    ((equivOfEqOfComplEq h e).unitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_obj_sheaf]) := by
  subst τ
  generalize_proofs _ h'
  revert h'
  rw [equivOfEqOfComplEq_rfl]
  exact fun _ ↦ enlargeEquivOfComplEq_unitIso_hom_app_hom_hom σ e M

@[simp] theorem equivOfEqOfComplEq_unitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection σ I) :
    ((equivOfEqOfComplEq h e).unitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_obj_sheaf]) := by
  subst τ
  generalize_proofs _ h'
  revert h'
  rw [equivOfEqOfComplEq_rfl]
  exact fun _ ↦ enlargeEquivOfComplEq_unitIso_inv_app_hom_hom σ e M

@[simp] theorem equivOfEqOfComplEq_counitIso_hom_app_hom_hom
    (M : RelativeDifferenceConnection τ J) :
    ((equivOfEqOfComplEq h e).counitIso.hom.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_obj_sheaf]) := by
  subst τ
  generalize_proofs _ h'
  revert h'
  rw [equivOfEqOfComplEq_rfl]
  exact fun _ ↦ enlargeEquivOfComplEq_counitIso_hom_app_hom_hom σ e M

@[simp] theorem equivOfEqOfComplEq_counitIso_inv_app_hom_hom
    (M : RelativeDifferenceConnection τ J) :
    ((equivOfEqOfComplEq h e).counitIso.inv.app M).hom.hom =
      eqToHom (by simp only [Functor.id_obj, Functor.comp_obj,
        equivOfEqOfComplEq_inverse, equivOfEqOfComplEq_obj_sheaf]) := by
  subst τ
  generalize_proofs _ h'
  revert h'
  rw [equivOfEqOfComplEq_rfl]
  exact fun _ ↦ enlargeEquivOfComplEq_counitIso_inv_app_hom_hom σ e M

end

/-- Identify pullback by a map equal to the identity with the identity functor,
allowing for a different expression for the shift on the source. -/
def pullbackIdOfEq {X : Scheme.{u}} {σ τ : X ⟶ X} (p : X ⟶ X)
    (hp : p ≫ σ = τ ≫ p) (h : τ = σ) (w : p = 𝟙 X) (I : X.IdealSheafData) :
    pullback p hp I ⋙ (equivOfEqOfComplEq h (I := I.comap p) (J := I)
      (by rw [w, Scheme.IdealSheafData.comap_id])).functor ≅ 𝟭 _ := by
  subst τ p
  exact pullbackId σ I

/-- Compare horizontal morphisms through a factorization of the base change,
even when the two presentations of the final shift differ. -/
def pullbackCompOfEq {X Y Z : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {υ υ' : Z ⟶ Z}
    (p : Y ⟶ X) (q : Z ⟶ Y) {r : Z ⟶ X}
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = υ ≫ q)
    (h : υ = υ') (hr : r ≫ σ = υ' ≫ r) (w : q ≫ p = r) (I : X.IdealSheafData) :
    pullback p hp I ⋙ pullback q hq (I.comap p) ⋙
      (equivOfEqOfComplEq h (I := (I.comap p).comap q) (J := I.comap r)
        (by rw [← w, Scheme.IdealSheafData.comap_comp])).functor ≅ pullback r hr I := by
  subst υ' r
  exact pullbackComp p q hp hq I

section

variable {X Y Z : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {υ υ' : Z ⟶ Z}
    {I : X.IdealSheafData} (E : RelativeDifferenceConnection σ I)

@[simp] theorem pullbackIdOfEq_hom_app_hom_hom {τ : X ⟶ X} (p : X ⟶ X)
    (hp : p ≫ σ = τ ≫ p) (h : τ = σ) (w : p = 𝟙 X) :
    ((pullbackIdOfEq p hp h w I).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, equivOfEqOfComplEq_obj_sheaf,
        pullback_obj_sheaf, w]) ≫ (FiniteLocallyFreeSheaf.pullbackId X).hom.app E.sheaf := by
  subst τ p
  exact pullbackId_hom_app_hom_hom σ I hp E

@[simp] theorem pullbackIdOfEq_inv_app_hom_hom {τ : X ⟶ X} (p : X ⟶ X)
    (hp : p ≫ σ = τ ≫ p) (h : τ = σ) (w : p = 𝟙 X) :
    ((pullbackIdOfEq p hp h w I).inv.app E).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackId X).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, equivOfEqOfComplEq_obj_sheaf,
          pullback_obj_sheaf, w]) := by
  subst τ p
  exact pullbackId_inv_app_hom_hom σ I hp E

variable (p : Y ⟶ X) (q : Z ⟶ Y) {r : Z ⟶ X}
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = υ ≫ q)
    (h : υ = υ') (hr : r ≫ σ = υ' ≫ r) (w : q ≫ p = r)

@[simp] theorem pullbackCompOfEq_hom_app_hom_hom :
    ((pullbackCompOfEq p q hp hq h hr w I).hom.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, equivOfEqOfComplEq_obj_sheaf,
        pullback_obj_sheaf]) ≫ (FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_sheaf, w]) := by
  subst υ' r
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact pullbackComp_hom_app_hom_hom p q hp hq I E

@[simp] theorem pullbackCompOfEq_inv_app_hom_hom :
    ((pullbackCompOfEq p q hp hq h hr w I).inv.app E).hom.hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_sheaf, w]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp q p).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, equivOfEqOfComplEq_obj_sheaf,
          pullback_obj_sheaf]) := by
  subst υ' r
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact pullbackComp_inv_app_hom_hom p q hp hq I E

/-- The bundle comparison for a factorization, with no change of shift left
in the source functor. -/
def pullbackCompOfEqForget (I : X.IdealSheafData) :
    pullback p hp I ⋙ pullback q hq (I.comap p) ⋙ forget υ _ ≅
      pullback r hr I ⋙ forget υ' _ := by
  subst υ' r
  exact Functor.isoWhiskerRight (pullbackCompOfEq p q hp hq rfl hr rfl I) (forget υ _)

@[simp] theorem pullbackCompOfEqForget_hom_app :
    (pullbackCompOfEqForget p q hp hq h hr w I).hom.app E =
      eqToHom (by simp only [Functor.comp_obj, forget_obj, pullback_obj_sheaf]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp q p).hom.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, forget_obj, pullback_obj_sheaf, w]) := by
  subst υ' r
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact pullbackComp_hom_app_hom_hom p q hp hq I E

@[simp] theorem pullbackCompOfEqForget_inv_app :
    (pullbackCompOfEqForget p q hp hq h hr w I).inv.app E =
      eqToHom (by simp only [Functor.comp_obj, forget_obj, pullback_obj_sheaf, w]) ≫
        (FiniteLocallyFreeSheaf.pullbackComp q p).inv.app E.sheaf ≫
        eqToHom (by simp only [Functor.comp_obj, forget_obj, pullback_obj_sheaf]) := by
  subst υ' r
  erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  exact pullbackComp_inv_app_hom_hom p q hp hq I E

end

section

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}

private theorem isEquivalence_pullback_comp (p : Y ⟶ X) (q : X ⟶ Y)
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = σ ≫ q) (w : q ≫ p = 𝟙 X)
    (I : X.IdealSheafData) :
    (pullback p hp I ⋙ pullback q hq (I.comap p)).IsEquivalence := by
  let a := enlargeEquivOfComplEq σ (I := (I.comap p).comap q) (J := I.comap (q ≫ p))
    (by rw [Scheme.IdealSheafData.comap_comp])
  suffices ((pullback p hp I ⋙ pullback q hq (I.comap p)) ⋙ a.functor).IsEquivalence from
    Functor.isEquivalence_of_comp_right _ a.functor
  rw [enlargeEquivOfComplEq_functor, Functor.assoc,
    Functor.isEquivalence_iff_of_iso (pullbackComp p q hp hq I)]
  suffices ∀ (r : X ⟶ X) (hr : r ≫ σ = σ ≫ r), r = 𝟙 X →
      (pullback r hr I).IsEquivalence from this _ _ w
  intro r hr hr'
  subst r
  let b := enlargeEquivOfComplEq σ (I := I.comap (𝟙 X)) (J := I)
    (by rw [Scheme.IdealSheafData.comap_id])
  suffices (pullback (𝟙 X) hr I ⋙ b.functor).IsEquivalence from
    Functor.isEquivalence_of_comp_right _ b.functor
  rw [enlargeEquivOfComplEq_functor]
  exact Functor.isEquivalence_of_iso (pullbackId σ I).symm

/-- Pullback along an equivariant isomorphism of schemes is an equivalence of
categories of relative difference connections. -/
instance isEquivalence_pullback (p : Y ⟶ X) [IsIso p] (e : p ≫ σ = τ ≫ p) :
    (pullback p e I).IsEquivalence := by
  have he : inv p ≫ τ = σ ≫ inv p := by
    rw [← cancel_mono p, Category.assoc, ← e, IsIso.inv_hom_id_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  let F := pullback p e I
  let G := pullback (inv p) he (I.comap p)
  let H := pullback p e ((I.comap p).comap (inv p))
  have := isEquivalence_pullback_comp p (inv p) e he (IsIso.inv_hom_id p) I
  have := isEquivalence_pullback_comp (inv p) p he e (IsIso.hom_inv_id p) (I.comap p)
  have := Functor.Faithful.of_comp F G
  have : H.Faithful := by
    unfold H
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    infer_instance
  have := Functor.Faithful.of_comp G H
  have := Functor.Full.of_comp_faithful G H
  exact { full := Functor.Full.of_comp_faithful F G
          essSurj := Functor.essSurj_of_comp_fully_faithful F G }

/-- Pullback by an equivariant isomorphism of schemes preserves and reflects
isomorphism of relative difference connections. -/
@[simp] theorem nonempty_iso_pullback_iff_of_isIso (p : Y ⟶ X) [IsIso p] (e : p ≫ σ = τ ≫ p)
    (E F : RelativeDifferenceConnection σ I) :
    Nonempty ((pullback p e I).obj E ≅ (pullback p e I).obj F) ↔ Nonempty (E ≅ F) :=
  (Functor.FullyFaithful.ofFullyFaithful (pullback p e I)).nonempty_iso_obj_iff

end

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
