/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-!
# The graph locus and concentration of cohomology

Off the chosen degree one must exclude the closure of the images of
the supports taken together. This gives a common neighbourhood even
for an unbounded complex.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) (K : Core (DerivedCategory X.Modules))

/-- The two tests on an open are simultaneous vanishing outside n
and the ordinary graph-line property of the remaining sheaf. -/
theorem le_derivedGraphLineLocus_iff_disjoint_and_graphLineProperty (U : S.Opens) :
    U ≤ f.derivedGraphLineLocus n K ↔
      (∀ j : ℤ, j ≠ n → Disjoint (U : Set S)
        (f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport)) ∧
      (f ∣_ U).graphLineProperty ((pullback (f ⁻¹ᵁ U).ι).core.obj
        ((homologyFunctor X.Modules n).core.obj K)) := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  rw [le_derivedGraphLineLocus_iff, ObjectProperty.singleCore_mapDerivedCategory_iff]
  apply and_congr
  · refine forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
    rw [Set.disjoint_image_right]
    simpa only [Scheme.Opens.range_ι] using! (f ⁻¹ᵁ U).ι.isZero_restrict_iff_disjoint_stalkSupport
      ((homologyFunctor X.Modules j).obj K.of)
  · exact ((f ∣_ U).graphLineProperty).prop_iff_of_iso
      (Core.isoMk ((restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _))

variable (M : Core X.Modules)

/-- For a sheaf placed in any one degree, test on the ordinary pullback. -/
theorem le_derivedGraphLineLocus_singleFunctor_iff (U : S.Opens) :
    U ≤ f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj M) ↔
      (f ∣_ U).graphLineProperty ((pullback (f ⁻¹ᵁ U).ι).core.obj M) := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let j := (f ⁻¹ᵁ U).ι
  let a := ((Scheme.Modules.restrictFunctor j).mapDerivedCategorySingleFunctor n).app M.of ≪≫
    (singleFunctor _ n).mapIso ((restrictFunctorIsoPullback j).app M.of)
  rw [le_derivedGraphLineLocus_iff]
  exact (((f ∣_ U).graphLineProperty.singleCore n).prop_iff_of_iso (Core.isoMk a)).trans
    ((f ∣_ U).graphLineProperty.singleCore_singleFunctor_obj_iff n _)

/-- The locus for a complex is the intersection of the locus of its
degree-n cohomology with the complement of the closure of the images
of all other cohomology supports. -/
theorem derivedGraphLineLocus_eq_inf_interior :
    f.derivedGraphLineLocus n K =
      f.derivedGraphLineLocus n ((singleFunctor X.Modules n).core.obj
        ((homologyFunctor X.Modules n).core.obj K)) ⊓
      TopologicalSpace.Opens.interior
        (⋃ j : ℤ, ⋃ _ : j ≠ n, f '' ((homologyFunctor X.Modules j).obj K.of).stalkSupport)ᶜ := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_derivedGraphLineLocus_iff_disjoint_and_graphLineProperty, le_inf_iff,
    le_derivedGraphLineLocus_singleFunctor_iff, ← TopologicalSpace.Opens.gc,
    Set.subset_compl_iff_disjoint_right, and_comm]
  simp only [Set.disjoint_iUnion_right]

end AlgebraicGeometry.Scheme.Hom
