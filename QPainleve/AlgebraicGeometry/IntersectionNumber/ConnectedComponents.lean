/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import QPainleve.AlgebraicGeometry.Cohomology.ConnectedComponents

/-! # Intersection numbers on connected components -/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [LocallyConnectedSpace C] [Fintype (ConnectedComponents C)]

/-- Intersection with a proper scheme is the sum of the intersections with its
connected components. -/
theorem intersectionNumber_eq_sum_connectedComponents {X : Scheme.{u}} (i : C ⟶ X)
    (a : LineBundleClass X) :
    intersectionNumber k i a = ∑ D : ConnectedComponents C,
      intersectionNumber k (Scheme.Opens.ι D.opens ≫ i) a := by
  simp only [← intersectionNumber_pullback k (Scheme.Opens.ι _) i, intersectionNumber_def k i]
  obtain ⟨L, hL⟩ := mk_surjective (LineBundleClass.pullback i a)
  rw [← hL, eulerDegree_mk, InvertibleSheaf.eulerDegree_def,
    Scheme.Modules.eulerCharBelow_eq_sum_pullback_connectedComponents k L.obj 2,
    Scheme.Modules.eulerCharBelow_eq_sum_pullback_connectedComponents k
      (InvertibleSheaf.trivial C).obj 2,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun D _ ↦
    (intersectionNumber_mk_eq_eulerCharBelow_sub k (Scheme.Opens.ι D.opens) L).symm

end TauCeti.AlgebraicGeometry.LineBundleClass
