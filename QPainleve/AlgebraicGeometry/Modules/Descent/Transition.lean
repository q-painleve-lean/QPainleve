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
