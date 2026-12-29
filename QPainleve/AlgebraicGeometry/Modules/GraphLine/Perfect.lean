/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import QPainleve.AlgebraicGeometry.Modules.Perfect.SmoothSection

/-! # Perfection of graph lines -/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {f : X ⟶ S} [Smooth f]

/-- Perfection follows from the intrinsic graph line criterion, even on a
nonseparated smooth scheme, because the recovered section is closed. -/
theorem graphLineProperty.isPerfect {M : Core X.Modules} (h : f.graphLineProperty M)
    (n : ℤ) : Scheme.Modules.isPerfect X ((singleFunctor X.Modules n).obj M.of) := by
  obtain ⟨s, _, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp h
  exact (Scheme.Modules.isPerfect X).prop_of_iso ((singleFunctor X.Modules n).mapIso e.symm)
    (isPerfect_pushforward_of_smooth_section s.id
      (S.isInvertible_le_isFiniteLocallyFree _ L.property) n)

/-- On a separated smooth scheme, the graph of any section carrying
any line bundle is perfect. -/
theorem isPerfect_graphLine [IsSeparated f]
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) (n : ℤ) :
    isPerfect X ((singleFunctor X.Modules n).obj (f.graphLine.obj p).of) := by
  have h : f.graphLineProperty (f.graphLine.obj p) := by
    rw [← f.graphLine_essImage]
    exact f.graphLine.obj_mem_essImage p
  exact h.isPerfect n

end AlgebraicGeometry.Scheme.Hom
