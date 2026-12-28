/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Reconstruction
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Coherence
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Evaluation
import QPainleve.AlgebraicGeometry.Modules.Pullback.Unit

/-!
# Pulling back boundary evaluations

Pullback of evaluations preserves the chosen period exclusions and commutes
with reconstruction of the map from the torsor to the scheme of centers.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open Functor.LaxMonoidal

universe u

open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U V : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U) (a : V ⟶ U)

local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)

local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology
local notation "β" => fun i ↦ ofAdd (o.intersectionForm (v i))
local notation "F" => pullback a.left
local notation "A'" => Functor.obj (TorsorWithMap.overMapPullback a) A

section Evaluations

variable (P : Sheaf.Torsor ((configurationGroupSheaf k N).over U))
    (e : BoundaryEvaluations k o v P)
local notation "P'" => Functor.obj (Sheaf.Torsor.overMapPullback a) P
local notation "P₂" => Sheaf.Torsor.restrict (fppfTopology.over V.left)
  V.iteratedSliceBackward P'
local notation "c" => WeightEvaluation.weightPullbackIso χ hJ hZ a P

/-- Pull a family of boundary evaluations back along a map of base schemes. -/
def pullEvaluations : BoundaryEvaluations k o v P' :=
  fun i ↦ c ((β) i) ≪≫ (F).mapIso (e i) ≪≫ pullbackObjUnitIso a.left

local notation "e'" => pullEvaluations k o v a P e

omit [Fintype I] in
/-- Each new evaluation is the old evaluation in the pullback comparison. -/
@[simp] theorem pullEvaluations_apply (i : I) :
    e' i = c ((β) i) ≪≫ (F).mapIso (e i) ≪≫ pullbackObjUnitIso a.left := by rfl

omit [Fintype I] in
/-- Restriction along the identity transports evaluations by the torsor comparison. -/
theorem pullEvaluations_id (i : I) :
    (pullEvaluations k o v (𝟙 U) P e i).hom =
      (((WeightEvaluation.overScheme χ U).transport hJ hZ).map
        (Sheaf.Torsor.restrictMap (fppfTopology.over U.left) U.iteratedSliceBackward
          ((Sheaf.Torsor.overMapPullbackId _ U).hom.app P))).app (.mk ((β) i)) ≫ (e i).hom := by
  erw [pullEvaluations_apply, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    pullbackObjUnitIso_id, (pullbackId U.left).hom.naturality]
  exact (WeightEvaluation.weightPullbackIso_id_assoc χ hJ hZ P ((β) i) (e i).hom)

omit [Fintype I] in
/-- Evaluations pulled back twice agree with those along the composite via torsor transport. -/
theorem pullEvaluations_comp {W : Over (Spec (CommRingCat.of k))} (b : W ⟶ V) (i : I) :
    (((WeightEvaluation.overScheme χ W).transport hJ hZ).map
      (Sheaf.Torsor.restrictMap (fppfTopology.over W.left) W.iteratedSliceBackward
        ((Sheaf.Torsor.overMapPullbackCompSymm _ a b (b ≫ a) rfl).hom.app P))).app (.mk ((β) i)) ≫
      (pullEvaluations k o v b P' e' i).hom =
        (pullEvaluations k o v (b ≫ a) P e i).hom := by
  simp only [pullEvaluations_apply, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  rw [← WeightEvaluation.weightPullbackIso_comp χ hJ hZ a b P ((β) i)]
  erw [← pullbackComp_inv_app_map_toUnit b.left a.left (e i).hom]
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id_app_assoc, Functor.map_comp, Category.assoc]
  rfl

section Naturality

variable {P} {Q : Sheaf.Torsor ((configurationGroupSheaf k N).over U)}
    (f : P ⟶ Q) (g : BoundaryEvaluations k o v Q)

local notation "f₁" => Sheaf.Torsor.restrictMap (fppfTopology.over U.left)
  U.iteratedSliceBackward f
local notation "f₂" => Sheaf.Torsor.restrictMap (fppfTopology.over V.left)
  V.iteratedSliceBackward (CategoryTheory.Functor.map (Sheaf.Torsor.overMapPullback a) f)

omit [Fintype I] in
/-- Pullback carries an evaluation-preserving torsor map to an evaluation-preserving map. -/
theorem pullEvaluations_naturality
    (h : ∀ i, (((WeightEvaluation.overScheme χ U).transport hJ hZ).map f₁).app (.mk ((β) i)) ≫
      (g i).hom = (e i).hom) (i : I) :
    (((WeightEvaluation.overScheme χ V).transport hJ hZ).map f₂).app (.mk ((β) i)) ≫
        (pullEvaluations k o v a Q g i).hom = (pullEvaluations k o v a P e i).hom := by
  simp only [pullEvaluations_apply, Iso.trans_hom, Functor.mapIso_hom]
  erw [← Category.assoc, WeightEvaluation.weightPullbackIso_naturality, Category.assoc,
    ← Functor.map_comp_assoc, h i]
  rfl

end Naturality

omit [Fintype I] in
/-- On a test scheme the tuple after base change is read at the corresponding origin. -/
@[simp] theorem evaluationTuple_pullEvaluations (T : Over V.left)
    (p : (P₂).sheaf.obj.obj (op T)) :
    evaluationTuple k o v P' e' T p =
      evaluationTuple k o v P e ((Over.map a.left).obj T)
        (Sheaf.Torsor.mapOrigin a P T p) := by
  funext i
  rw [evaluationTuple_apply, evaluationTuple_apply]
  refine ((χ).evaluation_weightPullbackIso_iff hJ hZ a P ((β) i) (e i) (e' i)).mp ?_ T p
  rw [pullEvaluations_apply, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Category.assoc, Category.assoc, pullback_ε, Iso.hom_inv_id, Category.comp_id]

/-- Every set of period exclusions is preserved under arbitrary base change. -/
theorem EvaluationsAdmissible.pullEvaluations
    (he : EvaluationsAdmissible k o v d roots P e) :
    EvaluationsAdmissible k o v d roots P' e' := by
  rw [evaluationsAdmissible_def] at he ⊢
  intro T p
  rw [evaluationTuple_pullEvaluations]
  exact he _ _

end Evaluations

local notation "ev" => boundaryEvaluation k o v d roots A
local notation "ev'" => boundaryEvaluation k o v d roots A'

/-- The boundary evaluations of the pulled back configuration are the pulled back family. -/
theorem boundaryEvaluation_overMapPullback :
    ev' = pullEvaluations k o v a A.left ev := by
  funext i
  apply ((((χ).overScheme V).evaluationEquiv hJ hZ ((β) i)
    ((A').left.restrict (fppfTopology.over V.left) V.iteratedSliceBackward))).symm.injective
  apply WeightEvaluation.EquivariantUnit.ext
  funext T p
  have H := congrFun (evaluationTuple_pullEvaluations k o v a A.left ev T p) i
  erw [evaluationTuple_boundaryEvaluation, evaluationTuple_apply] at H
  erw [boundaryEvaluation_coordinate, centerUnit_app, centerTuple_overMapPullback]
  exact H.symm

/-- Pulling back an evaluation commutes with its map to the tensor unit. -/
@[reassoc (attr := simp)] theorem weightPullbackIso_boundaryEvaluation (i : I) :
    ((χ).weightPullbackIso hJ hZ a A.left ((β) i)).hom ≫ (F).map (ev i).hom =
      (ev' i).hom ≫ ε F := by
  erw [boundaryEvaluation_overMapPullback, pullEvaluations_apply, Iso.trans_hom,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Category.assoc, pullback_ε,
    Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The comparison takes the new normalized section to the pullback of the old one. -/
@[simp] theorem boundaryEvaluation_inv_weightPullbackIso (i : I) :
    (ev' i).inv ≫ ((χ).weightPullbackIso hJ hZ a A.left ((β) i)).hom =
      ε F ≫ (F).map (ev i).inv := by
  erw [boundaryEvaluation_overMapPullback, pullEvaluations_apply, Iso.trans_inv,
    Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id, pullback_ε]

/-- Simplify the normalized section comparison inside a right-associated composite. -/
@[simp] theorem boundaryEvaluation_inv_weightPullbackIso_assoc (i : I)
    {Z : V.left.Modules}
    (h : (F).obj (((χ).overScheme U).weightLine hJ hZ ((β) i)
      (A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward)) ⟶ Z) :
    (ev' i).inv ≫ ((χ).weightPullbackIso hJ hZ a A.left ((β) i)).hom ≫ h =
      ε F ≫ (F).map (ev i).inv ≫ h := by
  erw [← Category.assoc, boundaryEvaluation_inv_weightPullbackIso, Category.assoc]

section Arrows

variable (B : TorsorWithMap (configurationAction k o v d roots) V)
    (f : B.left ⟶ (Sheaf.Torsor.overMapPullback a).obj A.left)

local notation "φ" => Sheaf.Torsor.restrictMap (fppfTopology.over V.left)
  V.iteratedSliceBackward f
local notation "τ" => CategoryTheory.Functor.map
  (WeightEvaluation.transport (WeightEvaluation.overScheme χ V) hJ hZ) φ

/-- A torsor map over a base arrow is an arrow of configurations precisely when
it identifies the boundary evaluations with their ordinary pullbacks. -/
theorem pullback_boundaryEvaluation_iff :
    (∀ i, (τ).app (.mk ((β) i)) ≫ ((χ).weightPullbackIso hJ hZ a A.left ((β) i)).hom ≫
      (F).map (ev i).hom = (boundaryEvaluation k o v d roots B i).hom ≫ ε F) ↔
      f.hom ≫ (A').hom.hom = B.hom.hom := by
  refine Iff.trans ?_ (transport_boundaryEvaluation_iff k o v d roots (A := B) (B := A') f)
  refine forall_congr' fun i ↦ ?_
  let t := (τ).app (.mk ((β) i))
  have ht := congrArg (t ≫ ·) (weightPullbackIso_boundaryEvaluation k o v d roots A a i)
  have h := ht.trans (Category.assoc t (ev' i).hom (ε F)).symm
  exact (iff_of_eq (congrArg (· = (boundaryEvaluation k o v d roots B i).hom ≫ ε F) h)).trans
    (cancel_mono (ε F))

end Arrows

section Reconstruction

variable (P : Sheaf.Torsor ((configurationGroupSheaf k N).over U))
    (e : BoundaryEvaluations k o v P) (he : EvaluationsAdmissible k o v d roots P e)

/-- Reconstructing from the pulled back evaluations recovers the base change
of the original configuration. -/
@[simp] theorem ofEvaluations_pullEvaluations :
    ofEvaluations k o v d roots ((Sheaf.Torsor.overMapPullback a).obj P)
      (pullEvaluations k o v a P e)
      (EvaluationsAdmissible.pullEvaluations k o v d roots a P e he) =
      (TorsorWithMap.overMapPullback a).obj (ofEvaluations k o v d roots P e he) := by
  let B := ofEvaluations k o v d roots P e he
  have H := ofEvaluations_boundaryEvaluation k o v d roots ((TorsorWithMap.overMapPullback a).obj B)
  refine Eq.trans ?_ H
  have hh := boundaryEvaluation_overMapPullback k o v d roots B a
  rw [show boundaryEvaluation k o v d roots B = e from
    funext (boundaryEvaluation_ofEvaluations k o v d roots P e he)] at hh
  congr 1
  exact hh.symm

end Reconstruction

end QPainleve.ToricQConnection.configurationStack
