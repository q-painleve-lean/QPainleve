/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Homology.SerreClass
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In

/-!
# Cohomological truncations of arrows modulo a Serre class

For a Serre class `P` of an abelian category `C`, consider the class
`(homologyIn P).trW` of arrows whose cofibers have cohomology in `P`.
By rotation, the same class tests the cohomology of their fibers.

Truncating both endpoints of such an arrow preserves this property, and the two
complementary truncations detect it jointly. This concerns the cone of a truncated
arrow. No compatibility of truncation with the formation of cones is required.
For example, one can truncate the restriction maps and the map computing global
sections of a toric diagram even when their endpoints have infinite-dimensional
cohomology.
-/

public section

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

open TStructure

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (P : ObjectProperty C) [P.IsSerreClass] {X Y : DerivedCategory C} (f : X ⟶ Y)

/-- An arrow has cofiber in `D_P(C)` exactly when every cohomology map is an
isomorphism modulo `P`. -/
theorem trW_homologyIn_iff :
    (homologyIn P).trW f ↔ ∀ i : ℤ, P.isoModSerre ((homologyFunctor C i).map f) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  exact ((homologyIn P).trW_iff_of_distinguished _ hT).trans
    ((homologyIn_iff _).trans (Triangle.forall_prop_homology_obj₃_iff _ (homologyFunctor C 0) hT P))

/-- The lower truncation preserves the Serre-class test in degrees below the cut.
In the remaining degrees the test is automatic. -/
theorem isoModSerre_homologyFunctor_map_truncLT_map_iff (i n : ℤ) :
    P.isoModSerre ((homologyFunctor C i).map ((t.truncLT n).map f)) ↔
      (i < n → P.isoModSerre ((homologyFunctor C i).map f)) := by
  by_cases hi : i < n
  · simp only [hi, true_implies]
    have := isIso_homologyFunctor_map_truncLTι_app X hi
    have := isIso_homologyFunctor_map_truncLTι_app Y hi
    apply P.isoModSerre.arrow_mk_iso_iff
    exact Arrow.isoMk
      (asIso ((homologyFunctor C i).map ((t.truncLTι n).app X)))
      (asIso ((homologyFunctor C i).map ((t.truncLTι n).app Y)))
      (by simp [← Functor.map_comp])
  · have hX : IsZero ((homologyFunctor C i).obj ((t.truncLT n).obj X)) :=
      isZero_of_isLE _ (n - 1) i (by lia)
    have hY : IsZero ((homologyFunctor C i).obj ((t.truncLT n).obj Y)) :=
      isZero_of_isLE _ (n - 1) i (by lia)
    rw [hX.eq_of_src ((homologyFunctor C i).map ((t.truncLT n).map f)) 0, P.isoModSerre_zero_iff]
    exact iff_of_true ⟨P.prop_of_isZero hX, P.prop_of_isZero hY⟩ (fun h ↦ (hi h).elim)

/-- The upper truncation preserves the Serre-class test at and above the cut.
In the remaining degrees the test is automatic. -/
theorem isoModSerre_homologyFunctor_map_truncGE_map_iff (i n : ℤ) :
    P.isoModSerre ((homologyFunctor C i).map ((t.truncGE n).map f)) ↔
      (n ≤ i → P.isoModSerre ((homologyFunctor C i).map f)) := by
  by_cases hi : n ≤ i
  · simp only [hi, true_implies]
    have := isIso_homologyFunctor_map_truncGEπ_app X hi
    have := isIso_homologyFunctor_map_truncGEπ_app Y hi
    symm
    apply P.isoModSerre.arrow_mk_iso_iff
    exact Arrow.isoMk
      (asIso ((homologyFunctor C i).map ((t.truncGEπ n).app X)))
      (asIso ((homologyFunctor C i).map ((t.truncGEπ n).app Y)))
      (by simp [← Functor.map_comp])
  · have hX : IsZero ((homologyFunctor C i).obj ((t.truncGE n).obj X)) :=
      isZero_of_isGE _ n i (by lia)
    have hY : IsZero ((homologyFunctor C i).obj ((t.truncGE n).obj Y)) :=
      isZero_of_isGE _ n i (by lia)
    rw [hX.eq_of_src ((homologyFunctor C i).map ((t.truncGE n).map f)) 0, P.isoModSerre_zero_iff]
    exact iff_of_true ⟨P.prop_of_isZero hX, P.prop_of_isZero hY⟩ (fun h ↦ (hi h).elim)

/-- The Serre-class test on a cohomology map can be performed on the two
complementary truncations of its underlying arrow. -/
theorem isoModSerre_homologyFunctor_map_iff_truncLT_and_truncGE (i n : ℤ) :
    P.isoModSerre ((homologyFunctor C i).map f) ↔
      P.isoModSerre ((homologyFunctor C i).map ((t.truncLT n).map f)) ∧
      P.isoModSerre ((homologyFunctor C i).map ((t.truncGE n).map f)) := by
  rw [isoModSerre_homologyFunctor_map_truncLT_map_iff,
    isoModSerre_homologyFunctor_map_truncGE_map_iff]
  exact ⟨fun h ↦ ⟨fun _ ↦ h, fun _ ↦ h⟩, fun h ↦ (lt_or_ge i n).elim h.1 h.2⟩

/-- The two complementary truncations of an arrow jointly detect whether its
cofiber has cohomology in `P`, for any choice of cut. -/
theorem trW_homologyIn_iff_truncLT_and_truncGE (n : ℤ) :
    (homologyIn P).trW f ↔
      (homologyIn P).trW ((t.truncLT n).map f) ∧ (homologyIn P).trW ((t.truncGE n).map f) := by
  simp only [trW_homologyIn_iff, ← forall_and,
    ← isoModSerre_homologyFunctor_map_iff_truncLT_and_truncGE]

end DerivedCategory
