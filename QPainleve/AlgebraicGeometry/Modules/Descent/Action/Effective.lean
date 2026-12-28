/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Transition
public import QPainleve.AlgebraicGeometry.Modules.Pullback.CommSq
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
  have hi' : IsIso ((pullback p).map (u[i]).hom) :=
    ((pullback p).mapIso (u[i])).isIso_hom
  have hj : IsIso ((pullback q).map (u[j]).hom) :=
    ((pullback q).mapIso (u[j])).isIso_hom
  have hx : (pullback p).map (u[i]).hom ≫ (θ).app W.obj =
      d ≫ (pullback q).map (u[j]).hom :=
    descentTransition_comm D s e
  have hμ : IsIso (μ (F[i] ⋙ pullback p) A W.obj) :=
    (Functor.Monoidal.μIso (F[i] ⋙ pullback p) A W.obj).isIso_hom
  refine (Functor.tensorHom_comp_map_iff (F[i]) (pullback p) (a i) (u[i]).hom (m i).smul k[i]
    (F[j]) (pullback q) (a j) (u[j]).hom (m j).smul k[j] θ
    ((pullback p).map (a i) ≫ (θ).app A ≫ (pullback q).map (inv (a j))) d ?_ hx ?_ ?_).symm
  · erw [Category.assoc, Category.assoc, ← (pullback q).map_comp, IsIso.inv_hom_id,
      (pullback q).map_id, Category.comp_id]
  · erw [Mod.tensorator_transportActionMap]
    exact Mod.ofIso_smul_comm (asIso (a i)) (u[i])
  · erw [Mod.tensorator_transportActionMap]
    exact Mod.ofIso_smul_comm (asIso (a j)) (u[j])

end Square

/-- Equivariance needs to be checked only on the canonical pairwise fibre products. -/
abbrev HasDescentActions : Prop :=
  ∀ i j, ActionsCommute a D m (i := i) (j := j) (IsPullback.of_hasPullback (f i) (f j)).toCommSq

omit [MonObj A] [∀ j, IsMonHom (a j)] in
/-- Pairwise equivariance implies equivariance on every overlap square. -/
theorem HasDescentActions.actionsCommute (h : HasDescentActions a D m)
    {R : Scheme.{u}} {i j : J} {p : R ⟶ T i} {q : R ⟶ T j}
    (s : CommSq p q (f i) (f j)) : ActionsCommute a D m s := by
  suffices ∀ {V : Scheme.{u}} {u : V ⟶ T i} {v : V ⟶ T j}
      (t : CommSq u v (f i) (f j)), ActionsCommute a D m t →
      ∀ (r : R ⟶ V), r ≫ u = p → r ≫ v = q → ActionsCommute a D m s from
    this _ (h i j) (Limits.pullback.lift p q s.w) (by simp) (by simp)
  intro V u v t ht r hu hv
  subst p q
  let c := (pullback u).map (a i) ≫ (pullbackCompIsoOfCommSq t).hom.app A ≫
    (pullback v).map (inv (a j))
  have hc : (pullback r).map c ≫ (pullbackComp r v).hom.app (B j) =
      (pullbackComp r u).hom.app (B i) ≫ (pullback (r ≫ u)).map (a i) ≫
        (pullbackCompIsoOfCommSq s).hom.app A ≫ (pullback (r ≫ v)).map (inv (a j)) := by
    simp only [c, Functor.map_comp, Category.assoc]
    erw [(pullbackComp r v).hom.naturality (inv (a j)),
      pullbackCompIsoOfCommSq_pullback_assoc t r s A, ← (pullbackComp r u).hom.naturality_assoc]
    rfl
  have hd := descentTransition_pullback D t r s
  apply (cancel_epi ((pullbackComp r u).hom.app (B i) ⊗ₘ
    (pullbackComp r u).hom.app (descentComponent D i))).mp
  have he' : (pullback r).map (μ (pullback u) (B i) (descentComponent D i) ≫
      (pullback u).map (m i).smul) ≫ (pullbackComp r u).hom.app (descentComponent D i) ≫
        descentTransition D s =
      (pullback r).map (c ⊗ₘ descentTransition D t) ≫
        (pullback r).map (μ (pullback v) (B j) (descentComponent D j) ≫
          (pullback v).map (m j).smul) ≫ (pullbackComp r v).hom.app (descentComponent D j) := by
    rw [← hd, ← (pullback r).map_comp_assoc, ← (pullback r).map_comp_assoc,
      Category.assoc, ht]
  have he'' := congrArg (μ (pullback r) ((pullback u).obj (B i))
    ((pullback u).obj (descentComponent D i)) ≫ ·) he'
  have hi := Functor.μ_comp_map_comp_app (pullbackComp r u).hom (m i).smul
  have hj := Functor.μ_comp_map_comp_app (pullbackComp r v).hom (m j).smul
  rw [comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc] at hi hj
  rw [reassoc_of% hi,
    ← μ_natural_assoc (pullback r) c (descentTransition D t), hj,
    tensorHom_comp_tensorHom_assoc, hc, hd, ← tensorHom_comp_tensorHom_assoc] at he''
  exact he''

variable (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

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
