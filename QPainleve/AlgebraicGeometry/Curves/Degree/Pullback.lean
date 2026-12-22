/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback.Basic
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Curves.Basic
import TauCeti.AlgebraicGeometry.Curves.Morphism

/-!
# Pullback of degrees on integral curves

A dominant morphism of proper integral curves multiplies degrees by its positive
function-field degree. The projection formula applies to finite dominant maps, including
maps between singular curves.

See [Stacks Project, Lemma 33.44.4](https://stacks.math.columbia.edu/tag/0AYU).
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {k : Type u} [Field k] {C D : Scheme.{u}}
  [C.Over (Spec (.of k))] [D.Over (Spec (.of k))]
  [C.IsCurveOver k] [D.IsCurveOver k]

/-- A dominant map of proper integral curves multiplies degrees by a fixed positive integer,
including when the source or the target is singular. -/
theorem exists_pos_eulerDegree_pullback (g : C ⟶ D)
    [g.IsOver (Spec (.of k))] [IsDominant g] :
    ∃ n : ℕ, 0 < n ∧ ∀ a : LineBundleClass D,
      eulerDegree k (pullback g a) = n * eulerDegree k a := by
  have hC := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) k
  have hD := Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := D) k
  have : IsFinite g := g.isFinite_of_isDominant_of_isCurveOver (k := k)
  have : RelativeDimensionLE 1 (D ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hD.le
  refine ⟨g.toRationalMap.topologicalDegree, ?_, ?_⟩
  · exact (Scheme.RationalMap.topologicalDegree_pos_iff k g.toRationalMap).2 (hC.trans hD.symm)
  · intro a
    rw [Scheme.Hom.topologicalDegree_toRationalMap]
    exact eulerDegree_pullback_of_isDominant k g a

end TauCeti.AlgebraicGeometry.LineBundleClass
