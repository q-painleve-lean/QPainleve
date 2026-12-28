/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Configuration.Reflection
public import QPainleve.Geometry.Toric.Period.LabelSwap
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-! # The collision locus of two centers on the same ray -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open AlgebraicGeometry.Scheme
open TauCeti SplitTorus QPainleve.CharacterTorus.Period QPainleve.Toric
open CategoryTheory.Sheaf.MulActionSheaf

universe u

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type u) [CommRing k] {I N : Type u} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) {v : I → N}
    {d : (Fintype.linearCombination ℤ v).ker} {roots : Set (Fintype.linearCombination ℤ v).ker}
    {b : Module.Basis (Fin 2) ℤ N}
    {i j : I} (h : v i = v j) (hne : i ≠ j)
    (hd : d ∈ (relationNorm b v).radical)
    (hr : relationReflection v (labelDifference_mem_relationRoots v h hne) '' roots = roots)
    {U : Over (Spec (CommRingCat.of k))}
    (A : TorsorWithMap (configurationAction k o v d roots) U)

local notation "α" => labelDifference v h
local notation "hα" => labelDifference_mem_relationRoots v h hne
local notation "pres" => admissible_reflection hd hα (isCorootLift_labelDifference v h b) hr
local notation "A'" => Functor.obj
  (periodShiftConfiguration k o v d roots α (Subtype.val α) (pres) U) A
local notation "P" => A.left.restrict (fppfTopology.over U.left) U.iteratedSliceBackward
local notation "z" => centerTuple k o v d roots A

/-- At every local origin the chosen lift acts as the transposition. -/
theorem centerTuple_reflection_labelDifference [DecidableEq I] (T : Over U.left)
    (p : (P).sheaf.obj.obj (op T)) :
    (centerTuple k o v d roots A' T p).val = (z T p).val ∘ Equiv.swap i j := by
  have he : Units.map T.hom.appTop.hom.toMonoidHom (periods k o v d roots A (ofAdd α)) =
      periodMap v (z T p).val (ofAdd α) :=
    DFunLike.congr_fun (periods_spec k o v d roots A T p) (ofAdd α)
  rw [centerTuple_periodShift, he, shiftCenters_labelDifference]

/-- Equality of centers is detected by the signed period, even over nonreduced bases. -/
theorem periods_labelDifference_eq_one_iff :
    periods k o v d roots A (ofAdd α) = 1 ↔
      ∀ (T : Over U.left) (p : (P).sheaf.obj.obj (op T)), (z T p).val i = (z T p).val j := by
  have he (T : Over U.left) (p : (P).sheaf.obj.obj (op T)) :
      Units.map T.hom.appTop.hom.toMonoidHom (periods k o v d roots A (ofAdd α)) =
        (z T p).val j / (z T p).val i :=
    (DFunLike.congr_fun (periods_spec k o v d roots A T p) (ofAdd α)).trans
      (periodMap_labelDifference v h _)
  constructor
  · intro eq T p
    have e := he T p
    rw [eq, map_one] at e
    exact (div_eq_one.mp e.symm).symm
  · intro eq
    refine units_ext_of_coversTop fppfTopology_le_fpqcTopology (P).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    rw [he T p, map_one, div_eq_one, eq T p]

/-- The transposition fixes the actual map from the given torsor precisely on the
collision locus. This statement concerns equality over the identity of the torsor. -/
theorem reflection_labelDifference_hom_eq_iff :
    (A').hom = A.hom ↔ periods k o v d roots A (ofAdd α) = 1 := by
  classical
  rw [periods_labelDifference_eq_one_iff]
  constructor
  · intro eq T p
    have he := congrFun (centerTuple_reflection_labelDifference k o h hne hd hr A T p) i
    erw [centerTuple_def, centerTuple_def, eq, Function.comp_apply, Equiv.swap_apply_left] at he
    rw [centerTuple_def]
    exact he
  · intro eq
    apply CategoryTheory.Sheaf.MulActionSheaf.hom_ext
    apply Sheaf.hom_ext
    have : U.iteratedSliceBackward.IsEquivalence := U.iteratedSliceEquiv.isEquivalence_inverse
    apply ((Functor.whiskeringLeft _ _ _).obj U.iteratedSliceBackward.op).map_injective
    ext T p
    apply (sectionCoordinates k o v d roots (op ((Over.map U.hom).obj T.unop))).injective
    apply Subtype.ext
    have he := centerTuple_reflection_labelDifference k o h hne hd hr A T.unop p
    have swap : (z T.unop p).val ∘ Equiv.swap i j = (z T.unop p).val := by
      funext a
      by_cases hi : a = i
      · simp [hi, eq T.unop p]
      by_cases hj : a = j
      · simp [hj, eq T.unop p]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [swap] at he
    erw [centerTuple_def, centerTuple_def] at he
    exact he

end QPainleve.ToricQConnection.configurationStack
