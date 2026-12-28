/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

/-!
# Underlying transitions of a quasicoherent descent datum
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    {f : ∀ j, T j ⟶ Y} (D : qcohPseudofunctor.DescentData f)

/-- The underlying module of a component of a quasicoherent descent datum. -/
abbrev descentComponent (j : J) : (T j).Modules := (D.obj j).obj

variable {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j))

/-- The transition of a quasicoherent descent datum on a commutative square. -/
abbrev descentTransition :
    (pullback p).obj (descentComponent D i) ⟶ (pullback q).obj (descentComponent D j) :=
  (D.hom (p ≫ f i) p q rfl s.w.symm).hom

/-- The transition as an isomorphism of the underlying modules. -/
abbrev descentTransitionIso :
    (pullback p).obj (descentComponent D i) ≅ (pullback q).obj (descentComponent D j) :=
  (ObjectProperty.ι _).mapIso (D.iso (p ≫ f i) p q rfl s.w.symm)

@[simp] theorem descentTransitionIso_hom :
    (descentTransitionIso D s).hom = descentTransition D s := rfl

@[simp] theorem descentTransitionIso_inv :
    (descentTransitionIso D s).inv = descentTransition D s.flip := by
  have h (z : R ⟶ Y) (hq : q ≫ f j = z) (hp : p ≫ f i = z) :
      (D.hom z q p hq hp).hom = descentTransition D s.flip := by
    subst z
    rfl
  exact h _ s.w.symm rfl

/-- Pulling a transition along an arrow into the overlap gives the transition
on the composite square. -/
theorem descentTransition_pullback {S : Scheme.{u}} (r : S ⟶ R)
    (t : CommSq (r ≫ p) (r ≫ q) (f i) (f j)) :
    (pullback r).map (descentTransition D s) ≫ (pullbackComp r q).hom.app (descentComponent D j) =
      (pullbackComp r p).hom.app (descentComponent D i) ≫ descentTransition D t := by
  have h := qcohPseudofunctor_pullHom_hom_eq (D.hom _ p q rfl s.w.symm) r _ _ rfl rfl
  erw [D.pullHom_hom r (p ≫ f i) ((r ≫ p) ≫ f i) (Category.assoc _ _ _).symm
    p q rfl s.w.symm (r ≫ p) (r ≫ q) rfl rfl] at h
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv] at h
  unfold descentTransition descentComponent
  erw [h, NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id_app_assoc]
  rfl

/-- Naturality of the canonical comparison along an arrow into an overlap. -/
@[reassoc] theorem pullbackCompIsoOfCommSq_pullback {S : Scheme.{u}} (r : S ⟶ R)
    (t : CommSq (r ≫ p) (r ≫ q) (f i) (f j)) (A : Y.Modules) :
    (pullback r).map ((pullbackCompIsoOfCommSq s).hom.app A) ≫
      (pullbackComp r q).hom.app ((pullback (f j)).obj A) =
      (pullbackComp r p).hom.app ((pullback (f i)).obj A) ≫
        (pullbackCompIsoOfCommSq t).hom.app A := by
  let E := (modulesPseudofunctor.toDescentData f).obj A
  have h := modulesPseudofunctor_pullHom (E.hom _ p q rfl s.w.symm) r _ _ rfl rfl
  erw [E.pullHom_hom r (p ≫ f i) ((r ≫ p) ≫ f i) (Category.assoc _ _ _).symm
    p q rfl s.w.symm (r ≫ p) (r ≫ q) rfl rfl] at h
  simp only [E, modulesPseudofunctor_toDescentData_obj_hom, pullbackCongr, eqToIso_refl,
    Iso.refl_hom, Iso.refl_inv] at h
  erw [h, NatTrans.id_app, NatTrans.id_app, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id_app_assoc]
  rfl

variable {W : QuasicoherentSheaf Y} (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D)

local notation "u[" j "]" => Iso.symm (qcohPullbackIsoOfToDescentDataIso e j)

/-- In any realization the transition is the usual comparison of iterated pullbacks. -/
theorem descentTransition_comm :
    (pullback p).map (u[i]).hom ≫ (pullbackCompIsoOfCommSq s).hom.app W.obj =
      descentTransition D s ≫ (pullback q).map (u[j]).hom := by
  erw [Iso.symm_hom, Iso.symm_hom, qcohPullbackIsoOfToDescentDataIso_inv,
    qcohPullbackIsoOfToDescentDataIso_inv]
  have t := congrArg InducedCategory.Hom.hom (e.inv.comm _ p q rfl s.w.symm)
  exact (congrArg₂ (· ≫ ·) (qcohPseudofunctor_map_toFunctor_map_hom p.op.toLoc
    (e.inv.hom i)) (qcohPseudofunctor_toDescentData_obj_hom f s W)).symm.trans
      (t.trans (congrArg (descentTransition D s ≫ ·)
        (qcohPseudofunctor_map_toFunctor_map_hom q.op.toLoc (e.inv.hom j))))

end AlgebraicGeometry.Scheme.Modules
