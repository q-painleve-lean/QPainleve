/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Action.Gluing
public import QPainleve.CategoryTheory.Monoidal.Functor.TensorComparison
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc

/-!
# Effective descent of module structures on a quasicoherent descent datum

Each local algebra comes with an identification with the pullback of a
fixed algebra. The sole extra condition on a descent datum for the underlying
sheaves is equivariance on the pairwise fibre products.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}}
    {f : ∀ j, T j ⟶ Y} {A : Y.Modules} [MonObj A]
    {B : ∀ j, (T j).Modules} [∀ j, MonObj (B j)]
    (a : ∀ j, B j ⟶ (pullback (f j)).obj A) [∀ j, IsMonHom (a j)] [∀ j, IsIso (a j)]
    (D : qcohPseudofunctor.DescentData f)

/-- The underlying module of a component of a quasicoherent descent datum. -/
abbrev descentComponent (j : J) : (T j).Modules := (D.obj j).obj

variable (m : ∀ j, ModObj (B j) (descentComponent D j))

/-- The module at a member of the cover, with the specified local action. -/
abbrev descentModule (j : J) : Mod (T j).Modules (B j) :=
  { X := descentComponent D j, mod := m j }

local notation "F[" i "]" => pullback (f i)
local notation "X[" j "]" => descentModule D m j

section Square

variable {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j))

local notation "θ" => Iso.hom (pullbackCompIsoOfCommSq s)
/-- The transition of a quasicoherent descent datum on a commutative square. -/
abbrev descentTransition :
    (pullback p).obj (descentComponent D i) ⟶ (pullback q).obj (descentComponent D j) :=
  (D.hom (p ≫ f i) p q rfl s.w.symm).hom

local notation "d" => descentTransition D s

/-- The transition of the sheaves intertwines the local actions via the
comparison of the two presentations of the algebra. -/
abbrev ActionsCommute : Prop :=
  μ (pullback p) (B i) (descentComponent D i) ≫ (pullback p).map (m i).smul ≫ d =
    (((pullback p).map (a i) ≫ (θ).app A ≫ (pullback q).map (inv (a j))) ⊗ₘ d) ≫
      μ (pullback q) (B j) (descentComponent D j) ≫ (pullback q).map (m j).smul

variable {W : QuasicoherentSheaf Y} (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D)

local notation "u[" j "]" => Iso.symm (qcohPullbackIsoOfToDescentDataIso e j)
local notation "k[" j "]" => Mod.transportActionMap
  (ObjectProperty.FullSubcategory.obj W : Y.Modules) (F[j]) (a j) (X[j]) (u[j])

/-- Equivariance on a square is exactly agreement of the transported maps. -/
theorem actionsCommute_iff :
    ActionsCommute a D m s ↔
      (pullback p).map k[i] ≫ (θ).app W.obj =
        (θ).app (A ⊗ W.obj) ≫ (pullback q).map k[j] := by
  have hi : IsIso ((pullback p).map (qcohPullbackIsoOfToDescentDataIso e i).hom) :=
    ((pullback p).mapIso (qcohPullbackIsoOfToDescentDataIso e i)).isIso_hom
  have hi' : IsIso ((pullback p).map (u[i]).hom) :=
    ((pullback p).mapIso (u[i])).isIso_hom
  have hj : IsIso ((pullback q).map (u[j]).hom) :=
    ((pullback q).mapIso (u[j])).isIso_hom
  have hx : (pullback p).map (u[i]).hom ≫ (θ).app W.obj =
      d ≫ (pullback q).map (u[j]).hom := by
    have t := (qcohPseudofunctor_toDescentData_obj_hom_comp_iff f s W (e.hom.hom i)
      (e.hom.hom j) (D.hom (p ≫ f i) p q rfl s.w.symm)).mp
        (e.hom.comm _ p q rfl s.w.symm)
    rw [← qcohPullbackIsoOfToDescentDataIso_hom,
      ← qcohPullbackIsoOfToDescentDataIso_hom] at t
    erw [← cancel_epi ((pullback p).map (qcohPullbackIsoOfToDescentDataIso e i).hom),
      ← Category.assoc, ← (pullback p).map_comp, Iso.symm_hom, Iso.hom_inv_id,
      (pullback p).map_id, Category.id_comp, ← Category.assoc, t, Category.assoc,
      ← (pullback q).map_comp, Iso.symm_hom, Iso.hom_inv_id, (pullback q).map_id, Category.comp_id]
  have hμ : IsIso (μ (F[i] ⋙ pullback p) A W.obj) :=
    (Functor.Monoidal.μIso (F[i] ⋙ pullback p) A W.obj).isIso_hom
  refine (Functor.tensorHom_comp_map_iff (F[i]) (pullback p) (a i) (u[i]).hom (m i).smul k[i]
    (F[j]) (pullback q) (a j) (u[j]).hom (m j).smul k[j] θ
    ((pullback p).map (a i) ≫ (θ).app A ≫ (pullback q).map (inv (a j))) d ?_ hx ?_ ?_).symm
  · erw [Category.assoc, Category.assoc, ← (pullback q).map_comp, IsIso.inv_hom_id,
      (pullback q).map_id, Category.comp_id]
  · erw [Mod.tensorator_transportActionMap]
    exact Mod.transportAction_comm (C := Y.Modules) W.obj (F[i]) (a i) (X[i]) (u[i])
  · erw [Mod.tensorator_transportActionMap]
    exact Mod.transportAction_comm (C := Y.Modules) W.obj (F[j]) (a j) (X[j]) (u[j])

end Square

/-- Equivariance needs to be checked only on the canonical pairwise fibre products. -/
abbrev HasDescentActions : Prop :=
  ∀ i j, ActionsCommute a D m (i := i) (j := j) (IsPullback.of_hasPullback (f i) (f j)).toCommSq

variable (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y) [A.IsQuasicoherent]

include hf

/-- For any realization of the underlying descent datum there is a unique
global action lifting the chosen identifications precisely when the local
actions respect all pairwise transitions. -/
theorem hasDescentActions_iff_existsUnique {W : QuasicoherentSheaf Y}
    (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D) :
    HasDescentActions a D m ↔
      ∃! r : ModObj (D := Y.Modules) A W.obj, ∀ j,
        ∃ t : X[j] ≅ (Mod.comap (a j)).obj
          (((F[j]).mapMod A).obj { X := W.obj, mod := r }),
            t.hom.hom = (qcohPullbackIsoOfToDescentDataIso e j).inv := by
  let : (W.obj : Y.Modules).IsQuasicoherent := W.property
  have := isQuasicoherent_tensorObj Y A W.obj
  refine Iff.trans ?_ (actionsAgree_iff_existsUnique_lifts (W.obj : Y.Modules) f hf a
    (fun j ↦ X[j]) (fun j ↦ (qcohPullbackIsoOfToDescentDataIso e j).symm))
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ actionsCommute_iff a D m
    (IsPullback.of_hasPullback (f i) (f j)).toCommSq e

variable {a D m} in
/-- Effective fpqc descent of left modules with possibly noncommutative scalars.
The global quasicoherent sheaf and its comparison isomorphism are outputs. -/
theorem HasDescentActions.effective (h : HasDescentActions a D m) :
    ∃ (W : QuasicoherentSheaf Y) (e : (qcohPseudofunctor.toDescentData f).obj W ≅ D),
      ∃! r : ModObj (D := Y.Modules) A W.obj, ∀ j,
        ∃ t : X[j] ≅ (Mod.comap (a j)).obj
          (((F[j]).mapMod A).obj { X := W.obj, mod := r }),
            t.hom.hom = (qcohPullbackIsoOfToDescentDataIso e j).inv := by
  have := Pseudofunctor.isEquivalence_toDescentData qcohPseudofunctor f hf
  let e := (qcohPseudofunctor.toDescentData f).objObjPreimageIso D
  exact ⟨_, e, (hasDescentActions_iff_existsUnique a D m hf e).mp h⟩

end AlgebraicGeometry.Scheme.Modules
