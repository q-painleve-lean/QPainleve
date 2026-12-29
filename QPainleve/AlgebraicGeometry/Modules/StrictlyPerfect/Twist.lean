/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Determinant
public import QPainleve.AlgebraicGeometry.VectorBundle.Determinant.Twist

/-!
# Twisting strictly perfect complexes by line bundles

Twisting by a line bundle leaves the virtual rank unchanged and multiplies
the determinant class by the line class raised to the virtual rank.
Only the virtual rank needs to be constant for this last formula.
-/

public section

open CategoryTheory MonoidalCategory CochainComplex
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

namespace isStrictlyPerfect

/-- Tensoring by a vector bundle multiplies virtual rank by its rank. -/
@[simp]
theorem virtualRank_map_tensorRight (h : isStrictlyPerfect X K) (E : FiniteLocallyFreeSheaf X)
    (x : X) :
    (h.map_tensorRight E).virtualRank x = h.virtualRank x * E.rank x := by
  obtain ⟨s, hs⟩ := h.support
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
  obtain ⟨s, hs⟩ := h.support
  rw [h.determinantClass_eq_prod hs, (h.map_tensorRight
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L)).determinantClass_eq_prod
    (s := s) (fun n hn ↦ (tensorRight L.obj).map_isZero (hs n hn))]
  simp only [h.term_map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L)]
  exact LineBundleClass.prod_mk_det_tensor _ _ _ _ _ fun x ↦
    (h.virtualRank_eq_sum hs x).symm.trans (hr x)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
