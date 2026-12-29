/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Twist

/-!
# Pullback and twisting of strictly perfect complexes

Under arbitrary termwise pullback the determinant class pulls back and
the virtual rank composes with the map of schemes. Twisting by a line
bundle leaves the virtual rank unchanged and multiplies the determinant
class by the line class raised to the virtual rank. Only the virtual rank
needs to be constant for this last formula.
-/

public section

open CategoryTheory MonoidalCategory CochainComplex
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

/-- Termwise pullback preserves strict perfectness, without flatness. -/
theorem map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) :
    isStrictlyPerfect Y (((pullback f).mapHomologicalComplex (.up ℤ)).obj K) := by
  obtain ⟨hb, hv⟩ := (isStrictlyPerfect_iff K).mp h
  exact (isStrictlyPerfect_iff _).mpr ⟨(pullback f).bounded_mapHomologicalComplex hb,
    fun n ↦ isFiniteLocallyFree_pullback f (hv n)⟩

/-- The bundle in degree `n` of the pullback is the pullback of the bundle in degree `n`. -/
@[simp]
lemma term_map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) (n : ℤ) :
    (h.map_pullback f).term n = (FiniteLocallyFreeSheaf.pullback f).obj (h.term n) := by
  apply ObjectProperty.FullSubcategory.ext
  rw [term_obj, FiniteLocallyFreeSheaf.pullback_obj_obj, term_obj,
    Functor.mapHomologicalComplex_obj_X]

/-- Pullback of a strictly perfect complex pulls back the determinant class. -/
@[simp]
theorem determinantClass_map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) :
    (h.map_pullback f).determinantClass = LineBundleClass.pullback f h.determinantClass := by
  obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1
  rw [h.determinantClass_eq_prod hs, (h.map_pullback f).determinantClass_eq_prod
    (s := s) (fun n hn ↦ (pullback f).map_isZero (hs n hn)),
    ← LineBundleClass.pullbackHom_apply, map_prod]
  exact Finset.prod_congr rfl fun n _ ↦ by
    rw [term_map_pullback, map_zpow, LineBundleClass.pullbackHom_apply,
      LineBundleClass.pullback_mk_det]

/-- Virtual rank commutes with arbitrary pullback. -/
@[simp]
theorem virtualRank_map_pullback (h : isStrictlyPerfect X K) (f : Y ⟶ X) (y : Y) :
    (h.map_pullback f).virtualRank y = h.virtualRank (f y) := by
  obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1
  rw [h.virtualRank_eq_sum hs, (h.map_pullback f).virtualRank_eq_sum
    (s := s) (fun n hn ↦ (pullback f).map_isZero (hs n hn))]
  simp only [h.term_map_pullback f, FiniteLocallyFreeSheaf.rank_pullback_apply]

/-- Tensoring termwise with a vector bundle preserves strict perfectness. -/
theorem map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X) :
    isStrictlyPerfect X (((tensorRight E.obj).mapHomologicalComplex (.up ℤ)).obj K) := by
  refine (isStrictlyPerfect_iff _).mpr ⟨(tensorRight E.obj).bounded_mapHomologicalComplex
    ((isStrictlyPerfect_iff K).mp h).1, fun n ↦ ?_⟩
  rw [Functor.mapHomologicalComplex_obj_X, ← h.term_obj n]
  exact (h.term n ⊗ E).property

/-- Tensor products of the terms are the terms of the twisted complex. -/
@[simp]
lemma term_map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (h.map_tensorRight E).term n = h.term n ⊗ E := by
  apply ObjectProperty.FullSubcategory.ext
  rw [term_obj, Functor.mapHomologicalComplex_obj_X, ← h.term_obj n]
  rfl

/-- Tensoring by a vector bundle multiplies virtual rank by its rank. -/
@[simp]
theorem virtualRank_map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X)
    (x : X) :
    (h.map_tensorRight E).virtualRank x = h.virtualRank x * E.rank x := by
  obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1
  rw [h.virtualRank_eq_sum hs, (h.map_tensorRight E).virtualRank_eq_sum
    (s := s) (fun n hn ↦ (tensorRight E.obj).map_isZero (hs n hn)), Finset.sum_mul]
  simp only [h.term_map_tensorRight E, FiniteLocallyFreeSheaf.rank_tensor_apply, Nat.cast_mul,
    mul_assoc]

/-- Twisting by a line bundle multiplies the determinant class by the
line bundle class raised to the virtual rank, including negative ranks. -/
theorem determinantClass_map_tensorRight (h : isStrictlyPerfect X K) (L : InvertibleSheaf X)
    (r : ℤ) (hr : ∀ x, h.virtualRank x = r) :
    (h.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).determinantClass =
      h.determinantClass * LineBundleClass.mk L ^ r := by
  obtain ⟨s, hs⟩ := (bounded_iff_exists_finset_isZero_X _ _).mp ((isStrictlyPerfect_iff K).mp h).1
  rw [h.determinantClass_eq_prod hs, (h.map_tensorRight
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).determinantClass_eq_prod
    (s := s) (fun n hn ↦ (tensorRight L.obj).map_isZero (hs n hn))]
  simp only [h.term_map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L)]
  exact LineBundleClass.prod_mk_det_tensor _ _ _ _ _ fun x ↦
    (h.virtualRank_eq_sum hs x).symm.trans (hr x)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
