/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Injective
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus

/-! # Maps to a point and the ranks of derived fibres -/

public section

open CategoryTheory Limits TauCeti

universe u w

namespace DerivedCategory

/-- Over a semisimple ring, maps to the regular module placed in degree `i` detect
vanishing of the `i`-th cohomology, without boundedness or finiteness hypotheses. -/
theorem subsingleton_hom_singleFunctor_iff_isZero_homology {k : Type u} [Ring k]
    [IsSemisimpleRing k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    (K : DerivedCategory (ModuleCat.{u} k)) (i : ℤ) :
    Subsingleton (K ⟶ (singleFunctor (ModuleCat k) i).obj (ModuleCat.of k k)) ↔
      IsZero ((homologyFunctor (ModuleCat k) i).obj K) := by
  rw [(homToInjectiveSingleAddEquiv K (ModuleCat.of k k) i).toEquiv.subsingleton_congr]
  let M := (homologyFunctor (ModuleCat k) i).obj K
  have := Module.projective_of_isSemisimpleRing k M
  refine ⟨fun h ↦ ModuleCat.isZero_iff_subsingleton.mpr ?_, fun h ↦ ⟨h.eq_of_src⟩⟩
  apply subsingleton_of_forall_eq (0 : M)
  intro x
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hx
  exact hf (ConcreteCategory.congr_hom (h.elim (ModuleCat.ofHom f) 0) x)

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (K : DerivedCategory (ModuleCat.{u} R)) {k : Type u} [Field k]

/-- At any field-valued point, vanishing of the derived fibre in degree `i`
is detected by maps to the field placed in that degree. -/
theorem subsingleton_hom_singleFunctor_iff_fieldHomologyRank_eq_zero
    (f : R →+* k) (i : ℤ) :
    Subsingleton (K ⟶ (singleFunctor (ModuleCat R) i).obj
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k))) ↔
      K.fieldHomologyRank f i = 0 := by
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  let e := ((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor i).app
    (ModuleCat.of k k)
  erw [← e.homToEquiv.subsingleton_congr, ← ((derivedExtendScalarsAdj f).homEquiv K
    ((singleFunctor (ModuleCat k) i).obj (ModuleCat.of k k))).subsingleton_congr,
    subsingleton_hom_singleFunctor_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
    fieldHomologyRank_eq, rank_zero_iff]

/-- With cohomological shifts, maps into a point shifted by `n` test degree `-n`. -/
theorem subsingleton_hom_singleFunctor_shift_iff_fieldHomologyRank_eq_zero
    (f : R →+* k) (n : ℤ) :
    Subsingleton (K ⟶ ((singleFunctor (ModuleCat R) 0).obj
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k)))⟦n⟧) ↔
      K.fieldHomologyRank f (-n) = 0 := by
  let e := ((singleFunctors (ModuleCat R)).shiftIso n (-n) 0 (by lia)).app
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of k k))
  exact e.homToEquiv.subsingleton_congr.trans
    (K.subsingleton_hom_singleFunctor_iff_fieldHomologyRank_eq_zero f (-n))

end DerivedCategory
