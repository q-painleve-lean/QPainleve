/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors
import QPainleve.Algebra.BigOperators.Fin

/-! # Computing the degrees of all tails of a chain -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {m : ℕ} {E : Fin (m + 1) → X.IdealSheafData}
    {k : Type u} [Field k] [X.Over (Spec (.of k))]

/-- A nonnegative intersection number on a projective line gives
the one-component tree, independently of its parametrization. -/
theorem HasNonnegativeTreeDegree.of_iso_projectiveLine
    {L : InvertibleSheaf X} {d : ℕ} {I : X.IdealSheafData}
    (e : projectiveLine k ≅ I.subscheme) [e.hom.IsOver (Spec (.of k))]
    (ha : intersectionNumber k I.subschemeι (LineBundleClass.mk L) = d) :
    HasNonnegativeTreeDegree k L I d :=
  .line e ((intersectionNumber_comp_of_isIso e.hom
    (comp_over e.hom (Spec (.of k))) _).trans ha)

/-- If each component meets the union of the later components in a
single rational point, the total degree on every tail is the sum of
its component degrees. -/
theorem hasNonnegativeTreeDegree_of_residualFactors
    (hu : ∀ i : Fin m, E i.castSucc = residualFactors E i.castSucc ⊓ E i.succ)
    (hp : ∀ i : Fin m,
      IsIso ((residualFactors E i.castSucc ⊔ E i.succ).subscheme ↘ Spec (.of k)))
    {L : InvertibleSheaf X} {d : Fin (m + 1) → ℕ}
    (ha : ∀ i, HasNonnegativeTreeDegree k L (residualFactors E i) (d i))
    (i : Fin (m + 1)) :
    HasNonnegativeTreeDegree k L (E i) (∑ j ∈ Finset.Ici i, d j) := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.sum_singleton, Fin.top_eq_last]
    simpa only [residualFactors_last] using ha (Fin.last m)
  | cast j ih =>
    rw [hu j, Fin.sum_Ici_castSucc]
    exact .union (ha j.castSucc) ih

end AlgebraicGeometry.Scheme.IdealSheafData
