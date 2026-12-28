/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Torsor.EquivariantMaps
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Morphism
public import QPainleve.ToricQConnection.Configuration.Pullback

/-!
# Configurations as compatible boundary evaluations over varying torsors

The fibrewise equivalence with boundary evaluations defines a presentation of
the total category. Restrictions along all its arrows use the monoidal comparison
of weight lines, even when both the base scheme and the torsor change.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)

local notation "Ω" => configurationAction k o v d roots
local notation "χ" => diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)
local notation "β" => fun i ↦ ofAdd (o.intersectionForm (v i))
local notation "hJ" => fppfTopology_le_fpqcTopology
local notation "hZ" => zariskiTopology_le_fppfTopology

/-- Admissible evaluations over a varying torsor. The lift puts the family in
the universe of equivariant maps of sheaves. -/
abbrev AdmissibleEvaluations
    (P : ∫ᶜ (Sheaf.torsorPseudofunctor (configurationGroupSheaf k N))) :=
  ULift.{u + 1} {e : BoundaryEvaluations k o v P.fiber //
    EvaluationsAdmissible k o v d roots P.fiber e}

local notation "E" => AdmissibleEvaluations k o v d roots

local notation "e₀ " P:arg => Equiv.toIso (Equiv.trans
  (boundaryEvaluationsEquiv k o v d roots (Pseudofunctor.CoGrothendieck.fiber P)) Equiv.ulift.symm)

/-- The presheaf of admissible boundary evaluations on the total category of torsors. -/
@[expose] def evaluationPresheaf :
    (∫ᶜ (Sheaf.torsorPseudofunctor (configurationGroupSheaf k N)))ᵒᵖ ⥤ Type (u + 1) :=
  (Ω).mapsPresheaf.copyObj (fun P ↦ E P.unop) fun P ↦ e₀ (unop P)

/-- The fibrewise correspondence between centre maps and evaluations is natural. -/
def evaluationPresheafIso :
    (Ω).mapsPresheaf ≅ evaluationPresheaf k o v d roots :=
  (Ω).mapsPresheaf.isoCopyObj (fun P ↦ E P.unop) fun P ↦ e₀ (unop P)

local notation "D" => evaluationPresheaf k o v d roots

/-- The total category of the configuration stack is equivalent to the opposite of the
category of elements of the presheaf of admissible boundary evaluations. -/
@[expose] def totalEquivalence :
    ∫ᶜ (configurationStack k o v d roots) ≌ (D).Elementsᵒᵖ :=
  let comparison := (Ω).mapElementsEquivalence
  let reindexed := comparison.changeFunctor (eqToIso (Ω).mapElementsEquivalence_functor)
  (reindexed.changeInverse (eqToIso (Ω).mapElementsEquivalence_inverse)).trans
    (Functor.Elements.equivalenceOfIso (evaluationPresheafIso k o v d roots)).op

variable {P Q : ∫ᶜ (Sheaf.torsorPseudofunctor (configurationGroupSheaf k N))}

/-- At each torsor the presheaf consists of all admissible evaluations. -/
theorem evaluationPresheaf_obj (P : ∫ᶜ (Sheaf.torsorPseudofunctor
    (configurationGroupSheaf k N))) : (D).obj (op P) = E P := rfl

@[simp] theorem evaluationPresheafIso_hom_app (t : (Ω).Maps P) :
    (((evaluationPresheafIso k o v d roots).hom.app (op P)) t).down.val =
      boundaryEvaluation k o v d roots (U := P.base)
        (CostructuredArrow.mk (Y := P.fiber) t) :=
  boundaryEvaluationsEquiv_apply k o v d roots P.fiber t

@[simp] theorem evaluationPresheafIso_inv_app (e : E P) :
    ((evaluationPresheafIso k o v d roots).inv.app (op P)) e =
      centerMapOfEvaluations k o v d roots P.fiber e.down.val e.down.property :=
  boundaryEvaluationsEquiv_symm_apply k o v d roots P.fiber e.down

local notation "A " e:arg => ofEvaluations k o v d roots Q.fiber
  (Subtype.val (ULift.down e)) (Subtype.property (ULift.down e))

/-- Restriction reconstructs the configuration and evaluates the composite centre map. -/
theorem evaluationPresheaf_map (f : P ⟶ Q) (e : E Q) :
    ((D).map (X := op Q) (Y := op P) f.op e).down.val =
      boundaryEvaluation k o v d roots (U := P.base)
        (CostructuredArrow.mk (Y := P.fiber)
          ((Ω).restrictAlong (P := P) (Q := Q) f (A e).hom)) := by
  erw [ofEvaluations_hom, ← boundaryEvaluationsEquiv_symm_apply k o v d roots Q.fiber e.down]
  exact boundaryEvaluationsEquiv_apply k o v d roots P.fiber
    ((Ω).restrictAlong (P := P) (Q := Q) f
      ((boundaryEvaluationsEquiv k o v d roots Q.fiber).symm e.down))

/-- The restriction acts on each evaluation through the weight comparison. -/
theorem evaluationPresheaf_map_hom (f : P ⟶ Q) (e : E Q) (i : I) :
    ((χ).weightsMap hJ hZ f.base f.fiber).hom.app (.mk ((β) i)) ≫
      (pullback f.base.left).map (e.down.val i).hom =
      (((D).map (X := op Q) (Y := op P) f.op e).down.val i).hom ≫
        Functor.LaxMonoidal.ε (pullback f.base.left) := by
  let B : TorsorWithMap Ω P.base := CostructuredArrow.mk (Y := P.fiber)
    ((Ω).restrictAlong (P := P) (Q := Q) f (A e).hom)
  let h : B ⟶ (TorsorWithMap.overMapPullback f.base).obj (A e) :=
    CostructuredArrow.homMk f.fiber ((Ω).restrictAlong_def f (A e).hom).symm
  have he := (pullback_boundaryEvaluation_iff k o v d roots (A e) f.base B f.fiber).mpr
    (TorsorWithMap.left_hom_comp_hom_hom h) i
  erw [boundaryEvaluation_ofEvaluations] at he
  erw [WeightEvaluation.weightsMap_hom_app, Category.assoc, evaluationPresheaf_map]
  exact he

/-- The arrow condition in the category of elements can be checked on the
individual boundary lines. No choices of local origins enter the test. -/
theorem evaluationPresheaf_map_eq_iff (f : P ⟶ Q) (e : E Q) (e' : E P) :
    (D).map (X := op Q) (Y := op P) f.op e = e' ↔
      ∀ i, ((χ).weightsMap hJ hZ f.base f.fiber).hom.app (.mk ((β) i)) ≫
        (pullback f.base.left).map (e.down.val i).hom =
          (e'.down.val i).hom ≫ Functor.LaxMonoidal.ε (pullback f.base.left) := by
  constructor
  · rintro rfl
    exact evaluationPresheaf_map_hom k o v d roots f e
  · intro h
    apply ULift.ext
    apply Subtype.ext
    funext i
    apply Iso.ext
    apply (cancel_mono (Functor.LaxMonoidal.ε (pullback f.base.left))).mp
    exact (evaluationPresheaf_map_hom k o v d roots f e i).symm.trans (h i)

local notation "T" => totalEquivalence k o v d roots
local notation "π₀" => Pseudofunctor.CoGrothendieck.map (torsorWithMapForget Ω)

/-- The equivalence is over torsors, including the map of schemes. -/
theorem totalEquivalence_functor_comp_π :
    (T).functor ⋙ (Functor.Elements.π D).leftOp = π₀ := by
  rfl

/-- The inverse equivalence also commutes with the projection to torsors. -/
theorem totalEquivalence_inverse_comp_forget :
    (T).inverse ⋙ π₀ = (Functor.Elements.π D).leftOp := by
  let e := Functor.Elements.equivalenceOfIso (evaluationPresheafIso k o v d roots)
  exact congrArg (e.op.inverse ⋙ ·) (Ω).fromMapElements_comp_forget

/-- On objects the forward functor takes all the labelled evaluations. -/
@[simp] theorem totalEquivalence_functor_obj_val (X : ∫ᶜ (configurationStack k o v d roots)) :
    ((T).functor.obj X).unop.val.down.val =
      boundaryEvaluation k o v d roots X.fiber := by
  exact evaluationPresheafIso_hom_app k o v d roots
    (P := (π₀).obj X) X.fiber.hom

/-- Reconstruction restores the equivariant map associated to the given evaluations. -/
@[simp] theorem totalEquivalence_inverse_obj_hom (X : (D).Elementsᵒᵖ) :
    ((T).inverse.obj X).fiber.hom = centerMapOfEvaluations k o v d roots
      X.unop.obj.unop.fiber X.unop.val.down.val X.unop.val.down.property := by
  exact evaluationPresheafIso_inv_app k o v d roots (P := X.unop.obj.unop) X.unop.val

/-- The morphism between elements is the underlying map of torsors. -/
@[simp] theorem totalEquivalence_functor_map_hom
    {X Y : ∫ᶜ (configurationStack k o v d roots)} (f : X ⟶ Y) :
    ((T).functor.map f).unop.hom = ((π₀).map f).op := by
  rfl

/-- Reconstructing an arrow retains its map of torsors in the fibre. -/
@[simp] theorem totalEquivalence_inverse_map_left {X Y : (D).Elementsᵒᵖ} (f : X ⟶ Y) :
    ((T).inverse.map f).fiber.left = f.unop.hom.unop.fiber := by
  rfl

end QPainleve.ToricQConnection.configurationStack
