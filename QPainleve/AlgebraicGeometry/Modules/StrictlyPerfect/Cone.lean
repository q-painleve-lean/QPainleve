/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Twist
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Pullback

/-!
# Determinant of a cone with acyclic restriction

Suppose a cone of the form `V[1] ⟶ A ⊗ L` restricts to an acyclic complex
on a nonempty scheme, with `V` coming from the base field. The virtual rank
of `A` is minus that of `V`, and the determinant of `A` is the determinant
of the cone times the corresponding power of `L`.
-/

public section

open CategoryTheory MonoidalCategory CochainComplex
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable {X B : Scheme.{u}} {A : CochainComplex X.Modules ℤ}


/-- An acyclic restriction trivializes the restricted determinant. -/
theorem pullback_determinantClass_eq_one_of_acyclic (h : isStrictlyPerfect X A)
    (j : B ⟶ X) (hj : (((pullback j).mapHomologicalComplex (.up ℤ)).obj A).Acyclic) :
    LineBundleClass.pullback j h.determinantClass = 1 := by
  rw [← determinantClass_map_pullback]
  exact (h.map_pullback j).determinantClass_eq_one_of_acyclic hj

/-- On a connected component meeting an acyclic restriction the virtual rank vanishes. -/
theorem virtualRank_eq_zero_of_acyclic_pullback [PreconnectedSpace X] [Nonempty B]
    (h : isStrictlyPerfect X A) (j : B ⟶ X)
    (hj : (((pullback j).mapHomologicalComplex (.up ℤ)).obj A).Acyclic) :
    h.virtualRank = 0 := by
  obtain ⟨b⟩ : Nonempty B := inferInstance
  funext x
  rw [h.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace x (j b),
    ← virtualRank_map_pullback, (h.map_pullback j).virtualRank_eq_zero_of_acyclic hj]
  rfl

variable {P : CochainComplex X.Modules ℤ}

/-- A zero-rank cone from `P[1]` into a line twist of `A` determines the
rank and determinant of `A`. No choice of a resolution of the cone is needed. -/
theorem virtualRank_and_determinantClass_of_mappingCone
    (hA : isStrictlyPerfect X A) (hP : isStrictlyPerfect X P)
    (L : InvertibleSheaf X) (g : P⟦(1 : ℤ)⟧ ⟶
      ((tensorRight L.obj).mapHomologicalComplex (.up ℤ)).obj A)
    (x : X) [PreconnectedSpace X] :
    let hc := (isStrictlyPerfect X).prop_mappingCone g
      ((isStrictlyPerfect X).le_shift (1 : ℤ) P hP)
      (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L))
    hc.virtualRank x = 0 →
      hA.virtualRank x = -hP.virtualRank x ∧
      hA.determinantClass = hc.determinantClass * hP.determinantClass⁻¹ *
        LineBundleClass.mk L ^ hP.virtualRank x := by
  intro hc h
  have hr : hA.virtualRank x = -hP.virtualRank x := by
    rw [show hc.virtualRank x = _ from virtualRank_mappingCone
      ((isStrictlyPerfect X).le_shift (1 : ℤ) P hP)
      (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) g x,
      virtualRank_map_tensorRight, InvertibleSheaf.rank_toFiniteLocallyFree_apply,
      Nat.cast_one, mul_one, hP.virtualRank_shift, Int.negOnePow_one, Units.val_neg,
      Units.val_one, neg_one_mul, sub_eq_zero] at h
    exact h
  refine ⟨hr, ?_⟩
  have he (y : X) : hA.virtualRank y = -hP.virtualRank x :=
    (hA.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace y x).trans hr
  rw [show hc.determinantClass = _ from determinantClass_mappingCone
    ((isStrictlyPerfect X).le_shift (1 : ℤ) P hP)
    (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L)) g,
    hP.determinantClass_shift, Int.negOnePow_one, Units.val_neg, Units.val_one, zpow_neg_one,
    hA.determinantClass_map_tensorRight L _ he, zpow_neg, div_mul_cancel, inv_mul_cancel_right]

/-- For a shifted source pulled back from a base with trivial Picard group,
acyclicity of the cone on any nonempty test scheme determines the rank and
determinant of the untwisted target. -/
theorem virtualRank_and_determinantClass_of_acyclic_pullback_mappingCone
    {S : Scheme.{u}} [Subsingleton (LineBundleClass S)] [PreconnectedSpace X] [Nonempty B]
    {V : CochainComplex S.Modules ℤ} (hA : isStrictlyPerfect X A)
    (hV : isStrictlyPerfect S V) (π : X ⟶ S) (L : InvertibleSheaf X)
    (g : (((pullback π).mapHomologicalComplex (.up ℤ)).obj V)⟦(1 : ℤ)⟧ ⟶
      ((tensorRight L.obj).mapHomologicalComplex (.up ℤ)).obj A)
    (j : B ⟶ X) (hj : (((pullback j).mapHomologicalComplex (.up ℤ)).obj (mappingCone g)).Acyclic)
    (x : X) :
    let hc := (isStrictlyPerfect X).prop_mappingCone g
      ((isStrictlyPerfect X).le_shift (1 : ℤ) _ (hV.map_pullback π))
      (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L))
    hA.virtualRank x = -hV.virtualRank (π x) ∧
      hA.determinantClass = hc.determinantClass * LineBundleClass.mk L ^ hV.virtualRank (π x) := by
  intro hc
  have hz := congrFun (hc.virtualRank_eq_zero_of_acyclic_pullback j hj) x
  have he := hA.virtualRank_and_determinantClass_of_mappingCone (hV.map_pullback π) L g x hz
  rw [hV.virtualRank_map_pullback, hV.determinantClass_map_pullback,
    show hV.determinantClass = 1 from Subsingleton.elim _ _, LineBundleClass.pullback_one,
    inv_one, mul_one] at he
  exact he

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
