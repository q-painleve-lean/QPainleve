/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Sites.Torsor.Postcomp
public import QPainleve.ToricQConnection.Configuration.Period.Basic
public import QPainleve.Geometry.Toric.Period.Shift
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-!
# Shifting configurations by powers of the period of any relation

An integral list of exponents acts on the centers whenever it preserves
the chosen period conditions. The underlying torsor stays unchanged.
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
    (w : (Fintype.linearCombination ℤ v).ker) (h : I → ℤ)
    (pres : ∀ {R : Type u} [CommRing R] (z : I → Rˣ),
      Admissible d roots (SplitTorus.periodMap v z) → Admissible d roots (SplitTorus.periodMap v
        (SplitTorus.shiftCenters (SplitTorus.periodMap v z (ofAdd w)) h z)))

local notation "B" => Spec (CommRingCat.of k)
local notation "Ω" => configurationAction k o v d roots

section Sheaf

local notation "t" => sectionCoordinates k o v d roots

private def periodShiftSection (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) : (Ω).sheaf.obj.obj U :=
  (t U).symm ⟨SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd w)) h (t U x).val,
    pres _ (t U x).property⟩

/-- The shift is a morphism of sheaves equivariant for the configuration torus. -/
def periodShiftAction : Ω ⟶ Ω where
  hom := ⟨{
    app U := ↾(periodShiftSection k o v d roots w h pres U)
    naturality {U V} f := by
      ext x
      apply (t V).injective
      apply Subtype.ext
      have e : (t V ((Ω).sheaf.obj.map f x)).val = fun i ↦
          Units.map f.unop.left.appTop.hom.toMonoidHom ((t U x).val i) :=
        funext (sectionCoordinates_map k o v d roots f x)
      funext i
      change (t V (periodShiftSection k o v d roots w h pres V ((Ω).sheaf.obj.map f x))).val i =
        (t V ((Ω).sheaf.obj.map f (periodShiftSection k o v d roots w h pres U x))).val i
      erw [sectionCoordinates_map]
      simp only [periodShiftSection, Equiv.apply_symm_apply]
      erw [e,
        SplitTorus.periodMap_map v (t U x).val f.unop.left.appTop.hom,
        MonoidHom.comp_apply]
      exact congrFun (SplitTorus.map_shiftCenters (Units.map f.unop.left.appTop.hom.toMonoidHom)
        (SplitTorus.periodMap v (t U x).val (ofAdd w)) (t U x).val h).symm i
    }⟩
  map_smul U g x := by
    apply (t U).injective
    apply Subtype.ext
    funext i
    change (t U (periodShiftSection k o v d roots w h pres U (g • x))).val i =
      (t U (g • periodShiftSection k o v d roots w h pres U x)).val i
    rw [sectionCoordinates_smul]
    simp only [periodShiftSection, Equiv.apply_symm_apply]
    rw [periodMap_sectionCoordinates_smul,
      SplitTorus.shiftCenters_apply, SplitTorus.shiftCenters_apply, sectionCoordinates_smul,
      mul_left_comm]

/-- The equivariant shift on sections multiplies coordinates by powers of their period at w. -/
@[simp] theorem sectionCoordinates_periodShiftAction (U : (Over B)ᵒᵖ) (x : (Ω).sheaf.obj.obj U) :
    (t U ((periodShiftAction k o v d roots w h pres).hom.hom.app U x)).val =
      SplitTorus.shiftCenters (SplitTorus.periodMap v (t U x).val (ofAdd w)) h (t U x).val :=
  congrArg Subtype.val ((t U).apply_symm_apply _)

end Sheaf

variable {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

/-- Shift the center map of a configuration, leaving the torsor and its morphisms unchanged. -/
def periodShiftConfiguration (U : Over B) : TorsorWithMap Ω U ⥤ TorsorWithMap Ω U :=
  TorsorWithMap.postcomp (periodShiftAction k o v d roots w h pres) U

/-- Express the configuration shift by postcomposition for use with the general torsor API. -/
theorem periodShiftConfiguration_eq_postcomp (U : Over B) :
    periodShiftConfiguration k o v d roots w h pres U =
      TorsorWithMap.postcomp (periodShiftAction k o v d roots w h pres) U := by rfl

local notation "F" => periodShiftConfiguration k o v d roots w h pres
local notation "A'" => Functor.obj
  (TorsorWithMap.postcomp (periodShiftAction k o v d roots w h pres) U) A

/-- The shift leaves the underlying torsor unchanged. -/
@[simp] theorem periodShift_obj_left :
    ((F U).obj A).left = A.left := by
  rw [periodShiftConfiguration_eq_postcomp]
  rfl

/-- Shifting postcomposes the center map with the restricted shift action. -/
@[simp] theorem periodShift_obj_hom :
    (A').hom = A.hom ≫ (overFunctor U).map (periodShiftAction k o v d roots w h pres) := by rfl

/-- The shift does not change the underlying map of torsors. -/
@[simp] theorem periodShift_map_left {A C : TorsorWithMap Ω U} (f : A ⟶ C) :
    ((F U).map f).left = eqToHom (periodShift_obj_left k o v d roots w h pres A) ≫
      f.left ≫ eqToHom (periodShift_obj_left k o v d roots w h pres C).symm := by
  unfold periodShiftConfiguration
  change f.left = 𝟙 A.left ≫ f.left ≫ 𝟙 C.left
  simp

local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "q" => periods k o v d roots A (ofAdd w)

/-- At every local origin the shift multiplies each coordinate by the indicated
power of the period of w. -/
theorem centerTuple_periodShift (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
    (centerTuple k o v d roots A' T p).val =
      SplitTorus.shiftCenters (Units.map T.hom.appTop.hom.toMonoidHom q) h
        (centerTuple k o v d roots A T p).val := by
  have e : Units.map T.hom.appTop.hom.toMonoidHom q =
      SplitTorus.periodMap v (centerTuple k o v d roots A T p).val (ofAdd w) :=
    DFunLike.congr_fun (periods_spec k o v d roots A T p) (ofAdd w)
  erw [e, centerTuple_def k o v d roots A' T p, centerTuple_def]
  exact sectionCoordinates_periodShiftAction k o v d roots w h pres (op ((Over.map U.hom).obj T))
    (A.hom.hom.hom.app (op (U.iteratedSliceBackward.obj T)) p)

/-- The period of a relation acquires the negative pairing with the shift. -/
theorem periods_periodShift (x : (Fintype.linearCombination ℤ v).ker) :
    periods k o v d roots ((F U).obj A) (ofAdd x) =
      periods k o v d roots A (ofAdd x) * q ^ (-(h ⬝ᵥ x.val)) := by
  rw [periodShiftConfiguration_eq_postcomp]
  refine units_ext_of_coversTop fppfTopology_le_fpqcTopology (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  rw [map_mul, map_zpow]
  refine (DFunLike.congr_fun (periods_spec k o v d roots A' T p) (ofAdd x)).trans ?_
  rw [centerTuple_periodShift, SplitTorus.shiftCenters_def, SplitTorus.periodMap_zpow_mul]
  exact congrArg (· * _) (DFunLike.congr_fun (periods_spec k o v d roots A T p).symm (ofAdd x))

/-- Shifting multiplies the evaluation at a label by the corresponding power of
the original period of w. -/
@[reassoc]
theorem boundaryEvaluation_periodShift (i : I) :
    (boundaryEvaluation k o v d roots A' i).hom =
      (boundaryEvaluation k o v d roots A i).hom ≫
        globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ h i) := by
  let χ := (diagonalizableWeightEvaluation fppfTopology k (configurationCharacters N)).overScheme U
  let β := ofAdd (o.intersectionForm (v i))
  refine characterLine_hom_ext zariskiTopology_le_fppfTopology
    (χ.character fppfTopology_le_fpqcTopology β) P _ _ fun T p ↦ ?_
  erw [Functor.map_comp, ← Category.assoc, frame_boundaryEvaluation k o v d roots A i T p,
    frame_boundaryEvaluation k o v d roots A' i T p, pullback_map_globalSectionsSmul,
    ← globalSectionsSmul_mul, centerTuple_periodShift, SplitTorus.shiftCenters_apply,
    Units.val_mul, ← map_zpow]
  rfl

/-- The inverse evaluation changes by the opposite power of the original period. -/
@[reassoc]
theorem boundaryEvaluation_inv_periodShift (i : I) :
    (boundaryEvaluation k o v d roots A' i).inv =
      globalSectionsSmul (𝟙_ U.left.Modules) ↑(q ^ (-(h i))) ≫
        (boundaryEvaluation k o v d roots A i).inv := by
  apply (cancel_mono (boundaryEvaluation k o v d roots A' i).hom).mp
  erw [Iso.inv_hom_id, boundaryEvaluation_periodShift, Category.assoc, Iso.inv_hom_id_assoc,
    zpow_neg, globalSectionsSmul_units_inv_comp]

end QPainleve.ToricQConnection.configurationStack
