/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Evaluation
public import QPainleve.ToricQConnection.Configuration.Stack
public import QPainleve.CategoryTheory.Sites.Torsor.MapOrigin

/-!
# Boundary evaluations on toric configurations

Each component of an equivariant map to the scheme of centers is a unit of
weight βᵢ on the torsor. It evaluates the corresponding weight line. The inverse
evaluation sends one to the section whose local coefficient is the reciprocal
center. A map of torsors is a configuration arrow precisely when it preserves
all these evaluations.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology
open scoped CategoryTheory.MonObj

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- The fppf sheaf of groups acting on the configuration space. -/
abbrev configurationGroupSheaf (N : Type u) [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] :=
  (fppfTopology.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u+1}.obj (configurationTorus k N)

local instance : AddGroup.FG (Module.Dual ℤ N) :=
  AddGroup.fg_iff_mul_fg.mpr ((CommGrpCat.isFG_iff _).mp (configurationCharacters N).property)

local notation "site" => fppfTopology.over (Spec (CommRingCat.of k))
local notation "χ" => WeightEvaluation.overScheme (diagonalizableWeightEvaluation fppfTopology k
  (configurationCharacters N)) U
local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "β" => fun i ↦ ofAdd (o.intersectionForm (v i))

section Coordinates

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots

/-- The configuration sheaf represents admissible tuples on each test scheme. -/
def sectionCoordinates (U : (Over B)ᵒᵖ) : (Ω).sheaf.obj.obj U ≃
    {t : I → Γ(U.unop.left, ⊤)ˣ // Admissible d roots (SplitTorus.periodMap v t)} :=
  letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  (uliftYonedaMulActionSheafSectionEquiv.{u+1} (J := site) (configurationTorus k N)
    (centerScheme k v d roots) U).trans (coordinatesEquiv k v d roots U.unop)

local notation "t" => sectionCoordinates k o v d roots

/-- The section represented by a scheme morphism has the coordinates of that morphism. -/
@[simp] theorem sectionCoordinates_represented (U : (Over B)ᵒᵖ)
    (x : U.unop ⟶ centerScheme k v d roots) :
    letI := centerAction k v d roots o.intersectionForm.toAddMonoidHom
    t U ((uliftYonedaMulActionSheafSectionEquiv.{u+1} (J := site) (configurationTorus k N)
      (centerScheme k v d roots) U).symm x) = coordinatesEquiv k v d roots U.unop x := by
  dsimp only [sectionCoordinates, Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]

/-- Restricting a section pulls back the coordinates on global units. -/
@[simp] theorem sectionCoordinates_map {U V : (Over B)ᵒᵖ} (f : U ⟶ V)
    (x : (Ω).sheaf.obj.obj U) (i : I) :
    (t V ((Ω).sheaf.obj.map f x)).val i =
      Units.map f.unop.left.appTop.hom.toMonoidHom ((t U x).val i) := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  unfold sectionCoordinates
  dsimp only [Equiv.trans_apply]
  erw [uliftYonedaMulActionSheafSectionEquiv_map, coordinatesEquiv_precomp]
  rfl

/-- The configuration torus acts on each coordinate through its labeled weight. -/
@[simp] theorem sectionCoordinates_smul (U : (Over B)ᵒᵖ)
    (g : (configurationGroupSheaf k N).obj.obj U)
    (x : (Ω).sheaf.obj.obj U)
    (i : I) :
    (t U (g • x)).val i =
      (diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)).eval U.unop g
        (ofAdd (o.intersectionForm (v i))) * (t U x).val i := by
  let := centerAction k v d roots o.intersectionForm.toAddMonoidHom
  unfold sectionCoordinates
  dsimp only [Equiv.trans_apply]
  erw [uliftYonedaMulActionSheafSectionEquiv_smul, coordinatesEquiv_smul]
  exact congrArg (· * _) (DFunLike.congr_fun (diagonalizableWeightEvaluation_eval
    fppfTopology k (configurationCharacters N) U.unop g).symm _)

end Coordinates

/-- The admissible coordinates at any local origin of the configuration. -/
def centerTuple (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    {t : I → Γ(T.left, ⊤)ˣ // Admissible d roots (SplitTorus.periodMap v t)} :=
  sectionCoordinates k o v d roots (op ((Over.map U.hom).obj T))
    (A.hom.hom.hom.app (op (U.iteratedSliceBackward.obj T)) p)

/-- Compute the tuple by evaluating the equivariant map on a local origin. -/
theorem centerTuple_def (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    centerTuple k o v d roots A T p =
      sectionCoordinates k o v d roots (op ((Over.map U.hom).obj T))
        (A.hom.hom.hom.app (op (U.iteratedSliceBackward.obj T)) p) := by rfl

section

variable {A} {B : TorsorWithMap (configurationAction k o v d roots) U}

/-- A torsor map intertwines the center maps if the tuples agree at all local origins. -/
theorem hom_ext_of_centerTuple
    (f : A.left ⟶ B.left)
    (h : ∀ (T : Over U.left) (p : (P).sheaf.obj.obj (op T)),
      (centerTuple k o v d roots B T ((Sheaf.Torsor.restrictMap
        (fppfTopology.over U.left) U.iteratedSliceBackward f).hom.hom.app (op T) p)).val =
        (centerTuple k o v d roots A T p).val) :
    f.hom ≫ B.hom.hom = A.hom.hom := by
  apply Sheaf.hom_ext
  have : U.iteratedSliceBackward.IsEquivalence := U.iteratedSliceEquiv.isEquivalence_inverse
  apply ((Functor.whiskeringLeft _ _ _).obj U.iteratedSliceBackward.op).map_injective
  ext T p
  apply (sectionCoordinates k o v d roots (op ((Over.map U.hom).obj T.unop))).injective
  apply Subtype.ext
  have he := h T.unop p
  erw [centerTuple_def, centerTuple_def, Sheaf.Torsor.restrictMap_hom_hom_app] at he
  exact he

end

/-- Each coordinate transforms by the boundary weight of its label. -/
def centerUnit (i : I) : (χ).EquivariantUnit ((β) i) P where
  app T p := (centerTuple k o v d roots A T p).val i
  naturality {T T'} f p := by
    unfold centerTuple
    erw [NatTrans.naturality_apply A.hom.hom.hom (U.iteratedSliceBackward.map f).op p,
      sectionCoordinates_map]
    rfl
  smul T g p := by
    unfold centerTuple
    erw [A.hom.map_smul (op (U.iteratedSliceBackward.obj T)) g p, sectionCoordinates_smul,
      WeightEvaluation.overScheme_eval]
    rfl

/-- The equivariant unit at an origin is its labeled center coordinate. -/
@[simp] theorem centerUnit_app (i : I) (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (centerUnit k o v d roots A i).app T p = (centerTuple k o v d roots A T p).val i := by rfl

/-- The evaluation isomorphism associated to the labeled center. -/
def boundaryEvaluation (i : I) :
    (χ).weightLine fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology ((β) i) P ≅
      𝟙_ U.left.Modules :=
  (χ).evaluationEquiv fppfTopology_le_fpqcTopology zariskiTopology_le_fppfTopology ((β) i) P
    (centerUnit k o v d roots A i)

local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology
local notation "t" => centerTuple k o v d roots A

/-- Recovering the equivariant unit from a boundary evaluation gives the original coordinate. -/
@[simp]
theorem boundaryEvaluation_coordinate (i : I) :
    ((χ).evaluationEquiv hJ hZ ((β) i) P).symm (boundaryEvaluation k o v d roots A i) =
      centerUnit k o v d roots A i :=
  Equiv.symm_apply_apply _ _

/-- At every local origin, the evaluation reads the corresponding center coordinate. -/
@[reassoc (attr := simp)]
theorem frame_boundaryEvaluation (i : I) (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    ((χ).weightFrame hJ hZ ((β) i) P T p).hom ≫
      (pullback T.hom).map (boundaryEvaluation k o v d roots A i).hom =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ U.left.Modules)) ↑((t T p).val i) :=
  (χ).frame_evaluationEquiv hJ hZ ((β) i) P (centerUnit k o v d roots A i) T p

/-- The normalized boundary section has the reciprocal center as its local coefficient. -/
theorem pullback_map_boundaryEvaluation_inv (i : I) (T : Over U.left)
    (p : (P).sheaf.obj.obj (op T)) :
    (pullback T.hom).map (boundaryEvaluation k o v d roots A i).inv =
      globalSectionsSmul ((pullback T.hom).obj (𝟙_ U.left.Modules)) ↑((t T p).val i)⁻¹ ≫
        ((χ).weightFrame hJ hZ ((β) i) P T p).hom := by
  rw [(χ).pullback_map_evaluation_inv hJ hZ ((β) i) P
    (boundaryEvaluation k o v d roots A i) T p, boundaryEvaluation_coordinate, centerUnit_app]

section Transport

variable {A} {B : TorsorWithMap (configurationAction k o v d roots) U} (f : A ⟶ B)
local notation "φ" => Sheaf.Torsor.restrictMap
  (fppfTopology.over U.left) U.iteratedSliceBackward f.left

/-- A configuration arrow preserves the entire admissible tuple at corresponding origins. -/
theorem centerTuple_map (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    centerTuple k o v d roots B T ((φ).hom.hom.app (op T) p) = t T p := by
  erw [Sheaf.Torsor.restrictMap_hom_hom_app]
  have h := congrArg (fun u ↦ u.hom.app (op (U.iteratedSliceBackward.obj T)) p)
    (TorsorWithMap.left_hom_comp_hom_hom f)
  exact congrArg (sectionCoordinates k o v d roots (op ((Over.map U.hom).obj T))) h

/-- The isomorphism of weight lines commutes with the labeled evaluations. -/
@[reassoc (attr := simp)]
theorem transport_boundaryEvaluation (i : I) :
    (((χ).transport hJ hZ).map φ).app (.mk ((β) i)) ≫
      (boundaryEvaluation k o v d roots B i).hom = (boundaryEvaluation k o v d roots A i).hom := by
  have he : (centerUnit k o v d roots B i).comp φ = centerUnit k o v d roots A i := by
    apply WeightEvaluation.EquivariantUnit.ext
    funext T p
    rw [WeightEvaluation.EquivariantUnit.comp_app, centerUnit_app, centerUnit_app, centerTuple_map]
  rw [boundaryEvaluation, boundaryEvaluation, WeightEvaluation.transport_evaluationEquiv, he]

/-- Normalized boundary sections correspond under transport of the weight lines. -/
@[reassoc (attr := simp)]
theorem boundaryEvaluation_inv_transport (i : I) :
    (boundaryEvaluation k o v d roots A i).inv ≫
      (((χ).transport hJ hZ).map φ).app (.mk ((β) i)) =
      (boundaryEvaluation k o v d roots B i).inv := by
  apply (cancel_mono (boundaryEvaluation k o v d roots B i).hom).mp
  erw [Category.assoc, transport_boundaryEvaluation, Iso.inv_hom_id, Iso.inv_hom_id]

end Transport

section Morphisms

variable {A} {B : TorsorWithMap (configurationAction k o v d roots) U}
    (f : A.left ⟶ B.left)
local notation "φ" => Sheaf.Torsor.restrictMap
  (fppfTopology.over U.left) U.iteratedSliceBackward f

/-- A torsor map preserves all labeled evaluations if and only if it commutes with the maps
to the center scheme, hence defines a morphism of configurations. -/
theorem transport_boundaryEvaluation_iff :
    (∀ i, (((χ).transport hJ hZ).map φ).app (.mk ((β) i)) ≫
      (boundaryEvaluation k o v d roots B i).hom = (boundaryEvaluation k o v d roots A i).hom) ↔
      f.hom ≫ B.hom.hom = A.hom.hom := by
  constructor
  · intro h
    apply hom_ext_of_centerTuple k o v d roots (A := A) (B := B) f
    intro T p
    funext i
    have he := ((χ).transport_evaluation_iff hJ hZ ((β) i) φ
      (boundaryEvaluation k o v d roots A i) (boundaryEvaluation k o v d roots B i)).mp
      (h i) T p
    erw [boundaryEvaluation_coordinate, boundaryEvaluation_coordinate, centerUnit_app,
      centerUnit_app] at he
    exact he
  · intro h i
    exact transport_boundaryEvaluation k o v d roots
      (CostructuredArrow.homMk f (CategoryTheory.Sheaf.MulActionSheaf.hom_ext h) : A ⟶ B) i

end Morphisms

section BaseChange

variable {V : Over (Spec (CommRingCat.of k))} (a : V ⟶ U)
local notation "A'" => Functor.obj (TorsorWithMap.overMapPullback a) A
local notation "P'" => Sheaf.Torsor.restrict (fppfTopology.over V.left)
  V.iteratedSliceBackward (CostructuredArrow.left A')

/-- Center coordinates of a restricted configuration agree with the original coordinates
at the same origin, identified through the equivalence of slice sites. -/
theorem centerTuple_overMapPullback (T : Over V.left) (p : (P').sheaf.obj.obj (op T)) :
    centerTuple k o v d roots A' T p =
      t ((Over.map a.left).obj T) (Sheaf.Torsor.mapOrigin a A.left T p) := by
  erw [Sheaf.Torsor.mapOrigin_def a A.left T p]
  apply Subtype.ext
  funext i
  unfold centerTuple
  erw [NatTrans.naturality_apply A.hom.hom.hom
    ((Over.iteratedSliceBackwardNaturalityIso a).inv.app T).op p,
    sectionCoordinates_map]
  erw [Over.iteratedSliceBackwardNaturalityIso_inv_app_left_left, Hom.id_appTop]
  rfl

end BaseChange

section Chart

variable (x : U ⟶ centerScheme k v d roots)

local notation "T" => Over.mk (𝟙 U.left)
local notation "p" => chartSectionEquiv k o v d roots x (op (U.iteratedSliceBackward.obj T)) 1

/-- At the identity origin of a chart the tuple consists of the original coordinates. -/
theorem centerTuple_chart :
    centerTuple k o v d roots (chart k o v d roots x) T p =
      coordinatesEquiv k v d roots U x := by
  erw [centerTuple_def, chart_hom_app, one_smul]
  apply Subtype.ext
  funext i
  erw [sectionCoordinates_map, sectionCoordinates_represented, Hom.id_appTop]
  rfl

end Chart

end QPainleve.ToricQConnection.configurationStack
