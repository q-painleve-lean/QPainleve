/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Genus.DegreeOne

/-! # Recognizing a projective line by two numerical tests -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme

/-- On an integral proper curve, a class of degree one forces the
constant field to be the ground field. Euler characteristic one
then gives genus zero and the curve is a projective line. -/
theorem exists_iso_projectiveLine_of_eulerCharBelow_eq_one_of_eulerDegree_eq_one
    {k : Type u} [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsIntegral C]
    [IsProper (C ↘ Spec (.of k))] (hd : topologicalKrullDim C ≤ 1)
    (hχ : LineBundleClass.eulerCharBelow k (X := C) 1 2 = 1)
    (L : LineBundleClass C) (hL : L.eulerDegree k = 1) :
    ∃ e : C ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  have ha := finrank_cohomology_zero_trivial_dvd_eulerDegree k
    (isField_of_universallyClosed k (C ↘ Spec (.of k))) L
  rw [hL, ← Nat.cast_one (R := ℤ), Int.natCast_dvd_natCast, Nat.dvd_one] at ha
  rw [← mk_trivial, eulerCharBelow_mk, Modules.eulerCharBelow_two, ha] at hχ
  refine exists_iso_projectiveLine_of_genus_eq_zero_of_eulerDegree_eq_one hd ?_ L hL
  omega

end AlgebraicGeometry.Scheme
