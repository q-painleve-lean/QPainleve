/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.CategoryTheory.Sites.MulActionSheaf
public import QPainleve.ToricQConnection.Configuration.Evaluation

/-!
# Configurations from boundary evaluations

Fix a torsor over a test scheme. A family of evaluations on its boundary weight lines
determines center coordinates at every local origin. If they pass the chosen exclusions,
they define an equivariant map to the localized scheme of centers. This is inverse to taking
boundary evaluations, and the maps of torsors preserving the evaluations are precisely
the arrows between the resulting configurations.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf GrothendieckTopology

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {U : Over (Spec (CommRingCat.of k))}

local notation "G" => configurationGroupSheaf k N
local notation "χ" => WeightEvaluation.overScheme (diagonalizableWeightEvaluation fppfTopology k
  (configurationCharacters N)) U
local notation "β" => fun i ↦ ofAdd (o.intersectionForm (v i))
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology
local notation "Ω" => configurationAction k o v d roots
local notation "J" => fppfTopology.over U.left
local notation "F" => U.iteratedSliceBackward

variable (P : Sheaf.Torsor ((configurationGroupSheaf k N).over U))
local notation "P₀" => Sheaf.Torsor.restrict J F P
local notation "X" => Functor.obj (Sheaf.Torsor.toMulActionSheaf (Sheaf.over G U)) P

/-- A labeled family of evaluations on the boundary weight lines of a fixed torsor. -/
abbrev BoundaryEvaluations :=
  ∀ i : I, (χ).weightLine hJ hZ ((β) i) P₀ ≅ 𝟙_ U.left.Modules

variable (e : BoundaryEvaluations k o v P)

/-- The tuple of values of the evaluations in the frames at one local origin. -/
def evaluationTuple (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) (i : I) : Γ(T.left, ⊤)ˣ :=
  (((χ).evaluationEquiv hJ hZ ((β) i) P₀).symm (e i)).app T p

omit [Fintype I] in
/-- Each coordinate is the value of the corresponding unit on the torsor. -/
theorem evaluationTuple_apply (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) (i : I) :
    evaluationTuple k o v P e T p i =
      (((χ).evaluationEquiv hJ hZ ((β) i) P₀).symm (e i)).app T p := by rfl

/-- The chosen period exclusions at every local origin. Taking all roots gives condition (G). -/
def EvaluationsAdmissible : Prop :=
  ∀ (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)),
    Admissible d roots (SplitTorus.periodMap v (evaluationTuple k o v P e T p))

/-- Admissibility is equivalent to the ring-level exclusions at every local origin. -/
theorem evaluationsAdmissible_def :
    EvaluationsAdmissible k o v d roots P e ↔
      ∀ (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)),
        Admissible d roots (SplitTorus.periodMap v (evaluationTuple k o v P e T p)) := Iff.rfl

/-- The exclusions at each origin can equivalently be tested after mapping to every
algebraically closed field. -/
theorem evaluationsAdmissible_iff_geometric :
    EvaluationsAdmissible k o v d roots P e ↔
      ∀ (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T))
        (L : Type u) [Field L] [IsAlgClosed L] (f : Γ(T.left, ⊤) →+* L),
        let a := (Units.map f.toMonoidHom).comp
          (SplitTorus.periodMap v (evaluationTuple k o v P e T p))
        ¬ IsOfFinOrder (a (ofAdd d)) ∧
          ∀ α ∈ roots, a (ofAdd α) ∉ Subgroup.zpowers (a (ofAdd d)) := by
  rw [evaluationsAdmissible_def]
  refine forall_congr' fun T ↦ forall_congr' fun p ↦ ?_
  rw [admissible_iff_geometric]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ admissible_iff _

local notation "Y₀" => Sheaf.MulActionSheaf.over Ω U

section Reconstruction

variable (he : EvaluationsAdmissible k o v d roots P e)

local notation "coord" => sectionCoordinates k o v d roots
local notation "t" => evaluationTuple k o v P e

private def sectionOfEvaluations (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) :
    (Ω).sheaf.obj.obj (op ((Over.map U.hom).obj T)) :=
  (coord (op ((Over.map U.hom).obj T))).symm ⟨t T p, he T p⟩

private theorem tuple_sectionOfEvaluations (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) :
    (coord (op ((Over.map U.hom).obj T))
      (sectionOfEvaluations k o v d roots P e he T p)).val = t T p := by
  rw [sectionOfEvaluations, Equiv.apply_symm_apply]

private def restrictedMapOfEvaluations : (X).restrict J F ⟶ (Y₀).restrict J F where
  hom := ⟨{
    app T := ↾(sectionOfEvaluations k o v d roots P e he T.unop)
    naturality {T T'} a := by
      ext p
      apply (coord (op ((Over.map U.hom).obj T'.unop))).injective
      apply Subtype.ext
      funext i
      erw [sectionCoordinates_map, tuple_sectionOfEvaluations, tuple_sectionOfEvaluations]
      exact (((χ).evaluationEquiv hJ hZ ((β) i) P₀).symm (e i)).naturality a.unop p
    }⟩
  map_smul T g p := by
    apply (coord (op ((Over.map U.hom).obj T.unop))).injective
    apply Subtype.ext
    funext i
    erw [sectionCoordinates_smul, tuple_sectionOfEvaluations, tuple_sectionOfEvaluations]
    have h := (((χ).evaluationEquiv hJ hZ ((β) i) P₀).symm (e i)).smul T.unop g p
    erw [WeightEvaluation.overScheme_eval] at h
    exact h

local notation "ρ" => restrictHomEquiv J (Equivalence.inverse (Over.iteratedSliceEquiv U)) X Y₀

/-- The equivariant center map defined by an admissible family of evaluations. -/
def centerMapOfEvaluations : X ⟶ Y₀ :=
  (ρ).symm (restrictedMapOfEvaluations k o v d roots P e he)

/-- The configuration on the original torsor determined by an admissible family of evaluations. -/
@[expose]
def ofEvaluations : TorsorWithMap Ω U :=
  CostructuredArrow.mk (Y := P) (centerMapOfEvaluations k o v d roots P e he)

local notation "A" => ofEvaluations k o v d roots P e he

/-- The underlying torsor is unchanged by reconstruction. -/
@[simp] theorem ofEvaluations_left : (A).left = P := by rfl

/-- The reconstructed configuration uses the center map determined by its evaluations. -/
@[simp] theorem ofEvaluations_hom : (A).hom = centerMapOfEvaluations k o v d roots P e he := by
  rfl

/-- At every local origin, the reconstructed tuple is obtained by evaluating its frames. -/
@[simp] theorem centerTuple_ofEvaluations (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) :
    (centerTuple k o v d roots A T p).val = t T p := by
  have h : ρ (A).hom =
      restrictedMapOfEvaluations k o v d roots P e he := Equiv.apply_symm_apply _ _
  have hp := congrArg (fun f ↦ f.hom.hom.app (op T) p) h
  erw [centerTuple_def k o v d roots A T p]
  refine Eq.trans ?_ (tuple_sectionOfEvaluations k o v d roots P e he T p)
  erw [restrictHomEquiv_apply] at hp
  exact congrArg (fun x ↦ (coord (op ((Over.map U.hom).obj T)) x).val) hp

/-- Each reconstructed evaluation is the given isomorphism of weight lines. -/
@[simp] theorem boundaryEvaluation_ofEvaluations (i : I) :
    boundaryEvaluation k o v d roots A i = e i := by
  apply ((χ).evaluationEquiv hJ hZ ((β) i) P₀).symm.injective
  apply WeightEvaluation.EquivariantUnit.ext
  funext T p
  erw [boundaryEvaluation_coordinate k o v d roots A i, centerUnit_app k o v d roots A i,
    centerTuple_ofEvaluations k o v d roots P e he]
  rfl

end Reconstruction

section Equivalence

variable (A : TorsorWithMap (configurationAction k o v d roots) U)
local notation "P₁" => A.left.restrict J F
local notation "ev" => boundaryEvaluation k o v d roots A

/-- Evaluating the boundary isomorphisms of a configuration recovers its center tuple. -/
@[simp] theorem evaluationTuple_boundaryEvaluation
    (T : Over U.left) (p : (P₁).sheaf.obj.obj (op T)) :
    evaluationTuple k o v A.left ev T p = (centerTuple k o v d roots A T p).val := by
  funext i
  rw [evaluationTuple, boundaryEvaluation_coordinate, centerUnit_app]

/-- Every configuration has an admissible family of evaluations. -/
theorem boundaryEvaluation_admissible : EvaluationsAdmissible k o v d roots A.left ev := by
  intro T p
  rw [evaluationTuple_boundaryEvaluation]
  exact (centerTuple k o v d roots A T p).property

/-- Reconstructing the center map of a configuration recovers the original map. -/
@[simp] theorem centerMapOfEvaluations_boundaryEvaluation :
    centerMapOfEvaluations k o v d roots A.left ev
      (boundaryEvaluation_admissible k o v d roots A) = A.hom := by
  let B := ofEvaluations k o v d roots A.left ev (boundaryEvaluation_admissible k o v d roots A)
  have hc : (𝟙 A.left : B.left ⟶ A.left).hom ≫ A.hom.hom = B.hom.hom := by
    refine (transport_boundaryEvaluation_iff k o v d roots (A := B) (B := A) (𝟙 A.left)).mp ?_
    intro i
    erw [Sheaf.Torsor.restrictMap_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
    exact congrArg Iso.hom (boundaryEvaluation_ofEvaluations k o v d roots A.left ev
      (boundaryEvaluation_admissible k o v d roots A) i).symm
  exact CategoryTheory.Sheaf.MulActionSheaf.hom_ext (hc.symm.trans (Category.id_comp _))

/-- The configuration obtained from its boundary evaluations is the original object. -/
@[simp] theorem ofEvaluations_boundaryEvaluation :
    ofEvaluations k o v d roots A.left ev (boundaryEvaluation_admissible k o v d roots A) = A := by
  rw [ofEvaluations, centerMapOfEvaluations_boundaryEvaluation]
  rfl

/-- Equivariant maps from a fixed torsor to the centers are equivalent to admissible
families of evaluations on its boundary weight lines. -/
def boundaryEvaluationsEquiv :
    (X ⟶ Y₀) ≃ {e : BoundaryEvaluations k o v P // EvaluationsAdmissible k o v d roots P e} where
  toFun f := ⟨boundaryEvaluation k o v d roots (CostructuredArrow.mk (Y := P) f),
    boundaryEvaluation_admissible k o v d roots (CostructuredArrow.mk (Y := P) f)⟩
  invFun e := centerMapOfEvaluations k o v d roots P e.val e.property
  left_inv f := centerMapOfEvaluations_boundaryEvaluation k o v d roots
    (CostructuredArrow.mk (Y := P) f)
  right_inv e := Subtype.ext (funext (boundaryEvaluation_ofEvaluations k o v d roots P
    e.val e.property))

/-- The forward map extracts the boundary evaluations. -/
@[simp] theorem boundaryEvaluationsEquiv_apply (f : X ⟶ Y₀) :
    (boundaryEvaluationsEquiv k o v d roots P f).val =
      boundaryEvaluation k o v d roots (CostructuredArrow.mk (Y := P) f) := by rfl

/-- The inverse equivalence constructs the center map. -/
@[simp] theorem boundaryEvaluationsEquiv_symm_apply
    (a : {e : BoundaryEvaluations k o v P // EvaluationsAdmissible k o v d roots P e}) :
    (boundaryEvaluationsEquiv k o v d roots P).symm a =
      centerMapOfEvaluations k o v d roots P a.val a.property := by rfl

end Equivalence

section Morphisms

variable (he : EvaluationsAdmissible k o v d roots P e)
    (Q : Sheaf.Torsor ((configurationGroupSheaf k N).over U))
    (e' : BoundaryEvaluations k o v Q) (he' : EvaluationsAdmissible k o v d roots Q e')

local notation "A₁" => ofEvaluations k o v d roots P e he
local notation "A₂" => ofEvaluations k o v d roots Q e' he'

/-- The criterion for a torsor map to give a configuration arrow, expressed directly
in terms of the two supplied families of evaluations. -/
theorem ofEvaluations_hom_iff (f : P ⟶ Q) :
    (∀ i, (((χ).transport hJ hZ).map (Sheaf.Torsor.restrictMap J F f)).app (.mk ((β) i)) ≫
      (e' i).hom = (e i).hom) ↔ f.hom ≫ (A₂).hom.hom = (A₁).hom.hom := by
  have h := transport_boundaryEvaluation_iff k o v d roots (A := A₁) (B := A₂) f
  simp only [boundaryEvaluation_ofEvaluations] at h
  exact h

/-- Arrows between the reconstructed objects are exactly evaluation-preserving torsor maps. -/
def ofEvaluationsHomEquiv :
    (A₁ ⟶ A₂) ≃ {f : P ⟶ Q //
      ∀ i, (((χ).transport hJ hZ).map (Sheaf.Torsor.restrictMap J F f)).app (.mk ((β) i)) ≫
        (e' i).hom = (e i).hom} where
  toFun f := ⟨f.left, (ofEvaluations_hom_iff k o v d roots P e he Q e' he' f.left).mpr
    (TorsorWithMap.left_hom_comp_hom_hom f)⟩
  invFun f := CostructuredArrow.homMk f.val (CategoryTheory.Sheaf.MulActionSheaf.hom_ext
    ((ofEvaluations_hom_iff k o v d roots P e he Q e' he' f.val).mp f.property))
  left_inv _ := CostructuredArrow.hom_ext _ _ rfl
  right_inv _ := Subtype.ext rfl

/-- The arrow correspondence forgets the compatibility proof. -/
@[simp] theorem ofEvaluationsHomEquiv_apply (f : A₁ ⟶ A₂) :
    (ofEvaluationsHomEquiv k o v d roots P e he Q e' he' f).val = f.left := by rfl

/-- The inverse correspondence lifts the supplied torsor map unchanged. -/
@[simp] theorem ofEvaluationsHomEquiv_symm_apply_left
    (f : {f : P ⟶ Q //
      ∀ i, (((χ).transport hJ hZ).map (Sheaf.Torsor.restrictMap J F f)).app (.mk ((β) i)) ≫
        (e' i).hom = (e i).hom}) :
    ((ofEvaluationsHomEquiv k o v d roots P e he Q e' he').symm f).left = f.val := by rfl

end Morphisms

end QPainleve.ToricQConnection.configurationStack
