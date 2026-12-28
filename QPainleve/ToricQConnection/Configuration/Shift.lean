/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Period
public import QPainleve.Geometry.Toric.CharacterTorus.Period.Shift
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-!
# Integral shifts of periodic configurations

The shift uses the normal period of the tuple itself. Orthogonality to the
normal class preserves this period, so shifts compose by addition. They are
equivariant for the translation action of the configuration torus and thus
act on configurations without any choice of origin.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme
open TauCeti DiagonalizableGroup QPainleve.CharacterTorus.Period
open CategoryTheory.Sheaf.MulActionSheaf

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) (roots : Set (Fintype.linearCombination ℤ v).ker)
    {h : I → ℤ} (hd : h ⬝ᵥ d.val = 0)

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots

section Sheaf

local notation "t" => sectionCoordinates k o v d roots

private def shiftSection (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) : (Ω).sheaf.obj.obj U :=
  (t U).symm ⟨SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd d)) h (t U x).val,
    (admissible_shiftCenters_iff hd _).mpr (t U x).property⟩

private theorem tuple_shiftSection (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) :
    (t U (shiftSection k o v d roots hd U x)).val =
      SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd d)) h (t U x).val := by
  rw [shiftSection, Equiv.apply_symm_apply]

/-- The shift is a morphism of sheaves equivariant for the configuration torus. -/
def shiftAction : Ω ⟶ Ω where
  hom := ⟨{
    app U := ↾(shiftSection k o v d roots hd U)
    naturality {U V} f := by
      ext x
      apply (t V).injective
      apply Subtype.ext
      have e : (t V ((Ω).sheaf.obj.map f x)).val = fun i ↦
          Units.map f.unop.left.appTop.hom.toMonoidHom ((t U x).val i) :=
        funext (sectionCoordinates_map k o v d roots f x)
      funext i
      change (t V (shiftSection k o v d roots hd V ((Ω).sheaf.obj.map f x))).val i =
        (t V ((Ω).sheaf.obj.map f (shiftSection k o v d roots hd U x))).val i
      erw [sectionCoordinates_map, tuple_shiftSection, tuple_shiftSection, e,
        SplitTorus.periodMap_map v (t U x).val f.unop.left.appTop.hom,
        MonoidHom.comp_apply]
      exact congrFun (SplitTorus.map_shiftCenters (Units.map f.unop.left.appTop.hom.toMonoidHom)
        (SplitTorus.periodMap v (t U x).val (ofAdd d)) (t U x).val h).symm i
    }⟩
  map_smul U g x := by
    apply (t U).injective
    apply Subtype.ext
    funext i
    change (t U (shiftSection k o v d roots hd U (g • x))).val i =
      (t U (g • shiftSection k o v d roots hd U x)).val i
    rw [sectionCoordinates_smul, tuple_shiftSection, tuple_shiftSection,
      periodMap_sectionCoordinates_smul,
      SplitTorus.shiftCenters_apply, SplitTorus.shiftCenters_apply, sectionCoordinates_smul,
      mul_left_comm]

/-- The equivariant shift on sections multiplies coordinates by powers of their own period. -/
@[simp] theorem sectionCoordinates_shiftAction (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) :
    (t U ((shiftAction k o v d roots hd).hom.hom.app U x)).val =
      SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd d)) h (t U x).val :=
  tuple_shiftSection k o v d roots hd U x

/-- Shifting by zero acts as the identity on the configuration sheaf. -/
@[simp] theorem shiftAction_zero :
    shiftAction k o v d roots (h := 0) (by simp) = 𝟙 Ω := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U (shiftSection k o v d roots (h := 0) (by simp) U x)).val = (t U x).val
  rw [tuple_shiftSection, SplitTorus.shiftCenters_zero]

/-- Successive shifts of the configuration sheaf add their exponents. -/
theorem shiftAction_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) :
    shiftAction k o v d roots hd ≫ shiftAction k o v d roots ld =
      shiftAction k o v d roots (h := h + l) (by rw [add_dotProduct, hd, ld, add_zero]) := by
  ext U x
  apply (t U).injective
  apply Subtype.ext
  change (t U (shiftSection k o v d roots ld U (shiftSection k o v d roots hd U x))).val =
    (t U (shiftSection k o v d roots
      (h := h + l) (by simp [add_dotProduct, hd, ld]) U x)).val
  rw [tuple_shiftSection, tuple_shiftSection, tuple_shiftSection,
    SplitTorus.periodMap_shiftCenters_of_orthogonal _ _ _ _ _ hd,
    SplitTorus.shiftCenters_add, add_comm l h]

/-- The inverse equivariant shift uses the opposite exponents. -/
def shiftActionIso : Ω ≅ Ω where
  hom := shiftAction k o v d roots hd
  inv := shiftAction k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero])
  hom_inv_id := by
    rw [shiftAction_add]
    simp
  inv_hom_id := by
    rw [shiftAction_add]
    simp

/-- The forward map is the shift by the given exponents. -/
@[simp] theorem shiftActionIso_hom :
    (shiftActionIso k o v d roots hd).hom = shiftAction k o v d roots hd := by rfl

/-- The inverse map shifts by the negative exponents. -/
@[simp] theorem shiftActionIso_inv :
    (shiftActionIso k o v d roots hd).inv =
      shiftAction k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero]) := by rfl

end Sheaf

variable {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- Shift the center map of a configuration, leaving the torsor and its morphisms unchanged.
The definition is exposed so that the old and new evaluations have definitionally equal
weight lines. -/
@[expose]
def shiftConfiguration (U : Over B) : TorsorWithMap Ω U ⥤ TorsorWithMap Ω U :=
  CostructuredArrow.map ((overFunctor U).map (shiftAction k o v d roots hd))

/-- The shift is an equivalence with inverse obtained by negating the exponents. -/
def shiftEquivalence (U : Over B) : TorsorWithMap Ω U ≌ TorsorWithMap Ω U :=
  CostructuredArrow.mapIso ((overFunctor U).mapIso (shiftActionIso k o v d roots hd))

/-- The forward functor in the equivalence is the specified shift. -/
@[simp] theorem shiftEquivalence_functor :
    (shiftEquivalence k o v d roots hd U).functor = shiftConfiguration k o v d roots hd U := by
  rfl

/-- The inverse functor shifts by the negative vector. -/
@[simp] theorem shiftEquivalence_inverse :
    (shiftEquivalence k o v d roots hd U).inverse =
      shiftConfiguration k o v d roots (h := -h) (by rw [neg_dotProduct, hd, neg_zero]) U := by
  rfl

/-- The zero shift fixes the configuration category. -/
@[simp] theorem shiftConfiguration_zero (U : Over B) :
    shiftConfiguration k o v d roots (h := 0) (by simp) U = 𝟭 _ := by
  unfold shiftConfiguration
  rw [shiftAction_zero, CategoryTheory.Functor.map_id]
  exact congrArg Cat.Hom.toFunctor ((CostructuredArrow.functor _).map_id _)

/-- Composition of shifts of configurations agrees with addition of exponents. -/
theorem shiftConfiguration_add {l : I → ℤ} (ld : l ⬝ᵥ d.val = 0) (U : Over B) :
    shiftConfiguration k o v d roots hd U ⋙ shiftConfiguration k o v d roots ld U =
      shiftConfiguration k o v d roots (h := h + l)
        (by rw [add_dotProduct, hd, ld, add_zero]) U := by
  unfold shiftConfiguration
  rw [← shiftAction_add k o v d roots hd ld, Functor.map_comp]
  exact congrArg Cat.Hom.toFunctor ((CostructuredArrow.functor _).map_comp _ _).symm

local notation "A'" => Functor.obj (shiftConfiguration k o v d roots hd U) A

/-- The shift leaves the underlying torsor unchanged. -/
@[simp] theorem shift_obj_left : (A').left = A.left := rfl

/-- Shifting postcomposes the center map with the restricted shift action. -/
@[simp] theorem shift_obj_hom :
    (A').hom = A.hom ≫ (overFunctor U).map (shiftAction k o v d roots hd) := by rfl

/-- The shift does not change the underlying map of torsors. -/
@[simp] theorem shift_map_left {A C : TorsorWithMap Ω U} (f : A ⟶ C) :
    ((shiftConfiguration k o v d roots hd U).map f).left = f.left := rfl

/-- Shifting then pulling back agrees with pulling back then shifting. -/
theorem shift_overMapPullback {V : Over B} (a : V ⟶ U) :
    shiftConfiguration k o v d roots hd U ⋙ TorsorWithMap.overMapPullback a =
      TorsorWithMap.overMapPullback a ⋙ shiftConfiguration k o v d roots hd V := by
  rfl

local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "q" => normalPeriod k o v d roots A

/-- At every local origin the shift multiplies each coordinate by the indicated
power of the normal period. -/
theorem centerTuple_shift (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (centerTuple k o v d roots A' T p).val =
      SplitTorus.shiftCenters (Units.map T.hom.appTop.hom.toMonoidHom q) h
        (centerTuple k o v d roots A T p).val := by
  have e : Units.map T.hom.appTop.hom.toMonoidHom q =
      SplitTorus.periodMap v (centerTuple k o v d roots A T p).val (ofAdd d) :=
    DFunLike.congr_fun (periods_spec k o v d roots A T p) (ofAdd d)
  erw [e, centerTuple_def k o v d roots A' T p, centerTuple_def]
  exact sectionCoordinates_shiftAction k o v d roots hd (op ((Over.map U.hom).obj T))
    (A.hom.hom.hom.app (op (U.iteratedSliceBackward.obj T)) p)

/-- The period of a relation acquires the negative pairing with the shift. -/
theorem periods_shift (x : (Fintype.linearCombination ℤ v).ker) :
    periods k o v d roots A' (ofAdd x) =
      periods k o v d roots A (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) := by
  refine units_ext_of_coversTop fppfTopology_le_fpqcTopology (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  rw [map_mul, map_zpow]
  refine (DFunLike.congr_fun (periods_spec k o v d roots A' T p) (ofAdd x)).trans ?_
  rw [centerTuple_shift, SplitTorus.shiftCenters_def, SplitTorus.periodMap_zpow_mul]
  exact congrArg (· * _) (DFunLike.congr_fun (periods_spec k o v d roots A T p).symm (ofAdd x))

/-- The normal period survives a shift orthogonal to the normal class. -/
@[simp] theorem normalPeriod_shift : normalPeriod k o v d roots A' = q := by
  unfold normalPeriod
  rw [periods_shift, hd, neg_zero, zpow_zero, mul_one]

/-- Shifting multiplies the evaluation at a label by the corresponding power of
the original normal period. -/
@[reassoc]
theorem boundaryEvaluation_shift (i : I) :
    (boundaryEvaluation k o v d roots A' i).hom =
      (boundaryEvaluation k o v d roots A i).hom ≫
        globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ h i) := by
  let χ := (diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)).overScheme U
  let β := ofAdd (o.intersectionForm (v i))
  refine characterLine_hom_ext zariskiTopology_le_fppfTopology
    (χ.character fppfTopology_le_fpqcTopology β) P _ _ fun T p ↦ ?_
  erw [Functor.map_comp, ← Category.assoc, frame_boundaryEvaluation k o v d roots A i T p,
    frame_boundaryEvaluation k o v d roots A' i T p, pullback_map_globalSectionsSmul,
    ← globalSectionsSmul_mul, centerTuple_shift, SplitTorus.shiftCenters_apply,
    Units.val_mul, ← map_zpow]
  rfl

/-- The normalized section scales by the inverse power of the normal period. -/
@[reassoc]
theorem boundaryEvaluation_inv_shift (i : I) :
    (boundaryEvaluation k o v d roots A' i).inv =
      globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ (-(h i))) ≫
        (boundaryEvaluation k o v d roots A i).inv := by
  apply (cancel_mono (boundaryEvaluation k o v d roots A' i).hom).mp
  erw [Iso.inv_hom_id, boundaryEvaluation_shift, Category.assoc, Iso.inv_hom_id_assoc, zpow_neg,
    globalSectionsSmul_units_inv_comp]

end QPainleve.ToricQConnection.configurationStack
