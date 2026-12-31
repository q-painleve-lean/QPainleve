/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Prod
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Noncollision
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Product
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation.Basic

/-!
# Evaluation with variable centers

Given a charge map `v : A →+ N`, evaluation sends a center character `c` and a torus
character `z` to the character `a ↦ c(a) * z(v(a))`. In the product model of the
source this is the morphism induced by the graph of `v` on exponents. Setting `z = 1`
gives a section. For free lattices over a field, evaluation remains dominant when the
centers vary in any nonempty open.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti DiagonalizableGroup
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj

namespace QPainleve.CharacterTorus

universe u

variable {A N : Type u} [AddCommGroup A] [AddCommGroup N]

/-- Evaluation in additive coordinates, also for character groups that are not finitely
generated. -/
def affineEvaluation (k : Type u) [CommRing k] (v : A →+ N) :
    scheme k (A × N) ⟶ scheme k A :=
  map k ((AddMonoidHom.id A).prod v)

/-- A regular monomial pulls back to its center exponent and its charge exponent. -/
@[simp]
theorem preimage_affineEvaluation_single (k : Type u) [CommRing k] (v : A →+ N)
    (a : A) (r : k) :
    (Spec.preimage (affineEvaluation k v)).hom (AddMonoidAlgebra.single a r) =
      AddMonoidAlgebra.single (a, v a) r := by
  rw [affineEvaluation, preimage_map]
  simp [AddMonoidAlgebra.mapDomainAlgHom]

/-- Evaluation and projection to the center torus agree on all period characters. -/
@[reassoc]
theorem affineEvaluation_comp_map_ker_subtype (k : Type u) [CommRing k] (v : A →+ N) :
    affineEvaluation k v ≫ map k v.ker.subtype =
      map k (AddMonoidHom.inl A N) ≫ map k v.ker.subtype := by
  have he : ((AddMonoidHom.id A).prod v).comp v.ker.subtype =
      (AddMonoidHom.inl A N).comp v.ker.subtype := by
    ext x
    · rfl
    exact x.property
  rw [affineEvaluation, ← map_comp, ← map_comp, he]

/-- The noncollision locus is invariant under the variable torus action. -/
@[simp]
theorem preimage_affineEvaluation_distinctCentersOpen (k : Type u) [CommRing k]
    {I : Type u} [Finite I] [DecidableEq I] (v : (I → ℤ) →+ N) :
    affineEvaluation k v ⁻¹ᵁ distinctCentersOpen k (fun i ↦ v (Pi.single i (1 : ℤ))) =
      map k (AddMonoidHom.inl (I → ℤ) N) ⁻¹ᵁ
        distinctCentersOpen k (fun i ↦ v (Pi.single i (1 : ℤ))) := by
  rw [← preimage_distinctPeriodsOpen, ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
    affineEvaluation_comp_map_ker_subtype]

instance isDominant_affineEvaluation (k : Type u) [CommRing k] (v : A →+ N) :
    IsDominant (affineEvaluation k v) := by
  have : IsDominant (map k (AddMonoidHom.fst A N) ≫ affineEvaluation k v) := by
    rw [affineEvaluation, ← map_comp, AddMonoidHom.fst_comp_prod, map_id]
    infer_instance
  exact IsDominant.of_comp (map k (AddMonoidHom.fst A N)) _

/-- Evaluation in additive coordinates pulls a monomial back along the graph of the charge map. -/
@[simp]
theorem affineRationalPullback_affineEvaluation_monomial (k : Type u) [Field k]
    [Module.Free ℤ A] [Module.Free ℤ N] (v : A →+ N) (a : A) :
    affineRationalPullback k (affineEvaluation k v).toRationalMap
        (monomial k (Multiplicative.ofAdd a)) =
      monomial k (Multiplicative.ofAdd (a, v a)) := by
  unfold affineEvaluation
  rw [affineRationalPullback_map ((AddMonoidHom.id A).prod v)
    (fun _ _ h ↦ congrArg Prod.fst h)]
  exact functionFieldMap_monomial k _ _ a

section FiniteCoordinates

variable {I : Type u} [Fintype I] (v : (I → ℤ) →ₗ[ℤ] N)

local notation "reprEquiv" => Finsupp.linearEquivFunOnFinite ℤ ℤ I

/-- The evaluation graph on finitely supported exponents, using the finite coordinate
identification for the center exponent. -/
@[expose]
def xEvaluationGraph : (I →₀ ℤ) →+ ((I → ℤ) × N) :=
  let repr := (reprEquiv).toAddEquiv.toAddMonoidHom
  repr.prod (v.toAddMonoidHom.comp repr)

/-- The center component of the evaluation graph determines the exponent. -/
theorem xEvaluationGraph_injective : Function.Injective (xEvaluationGraph v) :=
  fun _ _ h ↦ (reprEquiv).injective (congrArg Prod.fst h)

variable (k : Type u) [CommRing k]

/-- Evaluation on the joint torus as a morphism to the X torus of finitely supported
exponents. Each X character is the product of the corresponding center and charge
characters. -/
@[expose]
def xEvaluationMap : scheme k ((I → ℤ) × N) ⟶ scheme k (I →₀ ℤ) :=
  map k (xEvaluationGraph v)

instance : IsDominant (xEvaluationMap v k) :=
  isDominant_map k _ (xEvaluationGraph_injective v)

instance : (xEvaluationMap v k).IsOver (Spec (.of k)) :=
  ⟨map_structureMap k (xEvaluationGraph v)⟩

end FiniteCoordinates

variable [IsAddFG A] [IsAddFG N]

section CommRing

variable (k : Type u) [CommRing k]

local notation "L" B => FGCommGrpCat.of (Multiplicative B)
local notation:max "D" B:arg => groupScheme k (L B)
local notation "Dmap" f => groupSchemeMap k (FGCommGrpCat.ofHom (AddMonoidHom.toMultiplicative f))
local notation "π₁" => Dmap (AddMonoidHom.inl A N)
local notation "S" => Spec (CommRingCat.of k)
local notation "π₂" => Dmap (AddMonoidHom.inr A N)
local notation "c[" c "," hc "]" => (Over.homMk (U := 𝟙_ (Over S)) c hc)

/-- Evaluation of independent characters using a variable center and a charge map.
The domain models the product of the center and charge tori via `prodIso`. -/
def evaluation (v : A →+ N) : (D (A × N)) ⟶ (D A) :=
  Dmap ((AddMonoidHom.id A).prod v)

/-- The evaluation morphism is induced by the graph of the charge homomorphism. -/
theorem evaluation_def (v : A →+ N) :
    evaluation k v = Dmap ((AddMonoidHom.id A).prod v) := (rfl)

/-- Evaluate the independent characters on the charge torus at the specified center
point. This is specialization of the variable-center morphism with the center fixed. -/
def evaluationAtCenter (v : A →+ N) (c : S ⟶ (D A).X.left)
    (hc : c ≫ (D A).X.hom = 𝟙 S) :
    (D N).X.left ⟶ (D A).X.left :=
  centerSlice k c hc ≫ (evaluation k v).hom.hom.left

/-- Fixed-center evaluation is variable-center evaluation composed with the center slice. -/
@[reassoc]
theorem evaluationAtCenter_def (v : A →+ N) (c : S ⟶ (D A).X.left)
    (hc : c ≫ (D A).X.hom = 𝟙 S) :
    evaluationAtCenter k v c hc = centerSlice k c hc ≫ (evaluation k v).hom.hom.left := (rfl)

/-- Evaluation at a center depends only on the underlying point. -/
theorem evaluationAtCenter_congr (v : A →+ N) {c d : S ⟶ (D A).X.left} (h : c = d)
    {hc : c ≫ (D A).X.hom = 𝟙 S} {hd : d ≫ (D A).X.hom = 𝟙 S} :
    evaluationAtCenter k v c hc = evaluationAtCenter k v d hd := by
  subst d
  rfl

variable {k} in
private theorem eval_eq_mul (v : A →+ N) :
    (evaluation k v).hom.hom =
      (π₁).hom.hom * ((π₂).hom.hom ≫ (Dmap v).hom.hom) := by
  have h : ((AddMonoidHom.id A).prod v).toMultiplicative =
      (AddMonoidHom.inl A N).toMultiplicative *
        ((AddMonoidHom.inr A N).comp v).toMultiplicative := by
    exact MonoidHom.ext fun a ↦
      Prod.ext (add_zero a.toAdd).symm (zero_add (v a.toAdd)).symm
  rw [evaluation_def, h, groupSchemeMap_mul (R := k)
    (G := FGCommGrpCat.of (Multiplicative A)) (H := FGCommGrpCat.of (Multiplicative (A × N)))
    (AddMonoidHom.inl A N).toMultiplicative
    ((AddMonoidHom.inr A N).comp v).toMultiplicative,
    ← Grp.comp_hom_hom, ← groupSchemeMap_comp]
  rfl

variable {k} in
/-- Evaluation at a fixed center is the charge morphism followed by translation
by the center. -/
theorem evaluationAtCenter_eq_leftTranslation (v : A →+ N)
    (c : S ⟶ (D A).X.left) (hc : c ≫ (D A).X.hom = 𝟙 S) :
    evaluationAtCenter k v c hc =
      (Dmap v).hom.hom.left ≫ (leftTranslation c[c,hc]).hom.left := by
  let s : (D N).X ⟶ (D (A × N)).X :=
    Over.homMk (centerSlice k c hc) (by
      rw [← (π₂).hom.hom.w, centerSlice_snd_assoc])
  have h₁ : s ≫ (π₁).hom.hom = toUnit _ ≫ c[c,hc] := by
    ext : 1
    simp [s]
  have h₂ : s ≫ (π₂).hom.hom = 𝟙 _ := by
    ext : 1
    simp [s]
  have h := congrArg (fun p ↦ s ≫ p) (eval_eq_mul (k := k) v)
  rw [MonObj.comp_mul, ← Category.assoc, h₁, h₂, Category.id_comp] at h
  rw [← Over.comp_left, comp_leftTranslation_hom]
  exact congrArg Over.Hom.left h

/-- On points evaluation multiplies the center character by the pullback of the charge
character. -/
@[reassoc (attr := simp)]
theorem schemePointsMulEquiv_symm_comp_evaluation (v : A →+ N)
    (c : Multiplicative A →* kˣ) (z : Multiplicative N →* kˣ) :
    ((schemePointsMulEquiv (R := k) (A := k) (L (A × N))).symm
        (c.comp (AddMonoidHom.fst A N).toMultiplicative) *
      (schemePointsMulEquiv (R := k) (A := k) (L (A × N))).symm
        (z.comp (AddMonoidHom.snd A N).toMultiplicative)) ≫ (evaluation k v).hom.hom =
      (schemePointsMulEquiv (R := k) (A := k) (L A)).symm c *
        (schemePointsMulEquiv (R := k) (A := k) (L A)).symm (z.comp v.toMultiplicative) := by
  apply (schemePointsMulEquiv (R := k) (A := k) (L A)).injective
  rw [← map_mul, ← map_mul, evaluation, schemePointsMulEquiv_groupSchemeMap,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  ext a
  rfl

/-- Setting the charge character to the identity recovers the center. -/
@[reassoc (attr := simp)]
theorem section_evaluation (v : A →+ N) :
    (Dmap (AddMonoidHom.fst A N)).hom.hom.left ≫ (evaluation k v).hom.hom.left =
      𝟙 (D A).X.left := by
  rw [evaluation, ← Over.comp_left, ← Grp.comp_hom_hom, ← groupSchemeMap_comp]
  have hcomp : (FGCommGrpCat.ofHom ((AddMonoidHom.id A).prod v).toMultiplicative) ≫
      FGCommGrpCat.ofHom (AddMonoidHom.fst A N).toMultiplicative = 𝟙 (L A) := by
    apply FGCommGrpCat.hom_ext
    simp only [FGCommGrpCat.hom_hom_comp, FGCommGrpCat.hom_hom_ofHom, FGCommGrpCat.hom_hom_id]
    exact congrArg AddMonoidHom.toMultiplicative
      (AddMonoidHom.fst_comp_prod (AddMonoidHom.id A) v)
  rw [hcomp]
  simp

/-- The group-scheme evaluation agrees with the evaluation in additive coordinates. -/
@[reassoc]
theorem evaluation_comp_diagonalizableGroupSchemeIso (v : A →+ N) :
    (evaluation k v).hom.hom.left ≫ (diagonalizableGroupSchemeIso k (L A)).hom =
      (diagonalizableGroupSchemeIso k (L (A × N))).hom ≫ affineEvaluation k v :=
  groupSchemeMap_comp_diagonalizableGroupSchemeIso k ((AddMonoidHom.id A).prod v)

/-- Evaluation is dominant since it has a section obtained by setting the charge character
to the identity. -/
instance isDominant_evaluation (v : A →+ N) : IsDominant (evaluation k v).hom.hom.left := by
  have : IsDominant ((Dmap (AddMonoidHom.fst A N)).hom.hom.left ≫
      (evaluation k v).hom.hom.left) := by
    rw [section_evaluation]
    infer_instance
  exact IsDominant.of_comp (Dmap (AddMonoidHom.fst A N)).hom.hom.left _

/-- Evaluation is dominant on the inverse image of any nonempty open of the center torus. -/
theorem isDominant_evaluation_on_center_open
    [PreirreducibleSpace (groupScheme k (FGCommGrpCat.of (Multiplicative (A × N)))).X.left]
    (v : A →+ N) (U : (D A).X.left.Opens) [Nonempty U] :
    IsDominant (((π₁).hom.hom.left ⁻¹ᵁ U).ι ≫ (evaluation k v).hom.hom.left) := by
  let V := (π₁).hom.hom.left ⁻¹ᵁ U
  have hV : Nonempty V := inferInstanceAs (Nonempty ((π₁).hom.hom.left ⁻¹ᵁ U))
  have : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense (Set.nonempty_coe_sort.mp hV))
  exact inferInstanceAs (IsDominant (V.ι ≫ (evaluation k v).hom.hom.left))

/-- Equality after evaluating on a nonempty center open detects equality of the original
rational maps on the independent variables. -/
theorem comp_evaluation_on_center_open_eq_iff
    [IsIntegral (groupScheme k (FGCommGrpCat.of (Multiplicative (A × N)))).X.left]
    [IsIntegral (D A).X.left] (v : A →+ N) (U : (D A).X.left.Opens) [Nonempty U]
    {Z : Scheme.{u}} (f g : (D A).X.left ⤏ Z) :
    let e := ((π₁).hom.hom.left ⁻¹ᵁ U).ι ≫ (evaluation k v).hom.hom.left
    let : IsDominant e := isDominant_evaluation_on_center_open k v U
    e.toRationalMap.comp f = e.toRationalMap.comp g ↔ f = g := by
  dsimp only
  have := isDominant_evaluation_on_center_open k v U
  exact (Scheme.RationalMap.comp_left_injective _).eq_iff

end CommRing

variable (k : Type u) [Field k] [Module.Free ℤ A] [Module.Free ℤ N]

/-- Evaluation pulls a monomial of exponent `a` back to the joint center and charge
monomial of exponent `(a, v a)`. -/
@[simp]
theorem rationalPullback_evaluation_monomial (v : A →+ N) (a : A) :
    rationalPullback k (evaluation k v).hom.hom.left.toRationalMap
        (monomial k (Multiplicative.ofAdd a)) =
      monomial k (Multiplicative.ofAdd (a, v a)) := by
  unfold evaluation
  rw [rationalPullback_groupSchemeMap ((AddMonoidHom.id A).prod v)
    (fun _ _ h ↦ congrArg Prod.fst h)]
  exact functionFieldMap_monomial k _ _ a

end QPainleve.CharacterTorus
