/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # Uniform cohomological bounds on compact sets -/

public section

open CategoryTheory DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

/-- Local strictly perfect models give uniform bounds for the cohomology
at all points of a quasi-compact subset, even on a non-quasi-compact scheme. -/
theorem exists_bounds_on_of_isPerfect (hK : isPerfect X K) {s : Set X} (hs : IsCompact s) :
    ∃ a b : ℤ, ∀ x ∈ s, ∀ i : ℤ, x ∈ ((homologyFunctor _ i).obj K).stalkSupport →
      i ∈ Set.Icc a b := by
  refine hs.induction_on (p := fun s ↦ ∃ a b : ℤ, ∀ x ∈ s, ∀ i : ℤ,
    x ∈ ((homologyFunctor _ i).obj K).stalkSupport → i ∈ Set.Icc a b) ?_ ?_ ?_ ?_
  · exact ⟨0, 0, by simp⟩
  · intro s t h ht
    obtain ⟨a, b, hab⟩ := ht
    exact ⟨a, b, fun x hx ↦ hab x (h hx)⟩
  · intro s t hs ht
    obtain ⟨a, b, hab⟩ := hs
    obtain ⟨c, d, hcd⟩ := ht
    refine ⟨min a c, max b d, fun x hx i hi ↦ ?_⟩
    rcases hx with hx | hx
    · exact Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hab x hx i hi)
    · exact Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hcd x hx i hi)
  · intro x _
    obtain ⟨U, hx, P, hP, ⟨e⟩⟩ := (isPerfect_iff K).mp hK x
    let := HasDerivedCategory.standard U.toScheme.Modules
    obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff _ P).mp ((isStrictlyPerfect_iff P).mp hP).1
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx), a, b, fun y hy i hi ↦ ?_⟩
    have hm : (⟨y, hy⟩ : U.toScheme) ∈ ((homologyFunctor _ i).obj (Q.obj P)).stalkSupport := by
      let f := (homologyFunctor _ i).mapIso e ≪≫
        ((restrictFunctor U.ι).mapDerivedCategoryCompHomologyFunctorIso i).app K
      rw [stalkSupport_eq_of_iso f, Functor.comp_obj, stalkSupport_restrictFunctor]
      exact hi
    have hn : ¬ Limits.IsZero ((homologyFunctor _ i).obj (Q.obj P)) := by
      rw [isZero_iff_forall_subsingleton_stalk]
      exact fun h ↦ (not_nontrivial_iff_subsingleton.mpr (h _)) (mem_stalkSupport.mp hm)
    exact ⟨le_of_not_gt (fun h ↦ hn (isZero_of_isGE _ a i h)),
      le_of_not_gt (fun h ↦ hn (isZero_of_isLE _ b i h))⟩

/-- A perfect complex with quasi-compact support is cohomologically bounded. -/
theorem bounded_of_isPerfect_of_isCompact_cohomologySupport
    (hK : isPerfect X K) (hs : IsCompact (cohomologySupport K)) : TStructure.t.bounded K := by
  obtain ⟨a, b, hab⟩ := exists_bounds_on_of_isPerfect hK hs
  have hz (i : ℤ) (hi : i ∉ Set.Icc a b) : Limits.IsZero ((homologyFunctor _ i).obj K) := by
    rw [isZero_iff_forall_subsingleton_stalk]
    intro x
    rw [← not_nontrivial_iff_subsingleton, ← mem_stalkSupport]
    exact fun h ↦ hi (hab x (mem_cohomologySupport_iff.mpr ⟨i, h⟩) i h)
  exact ⟨⟨a, (isGE_iff _ _).mpr fun i hi ↦ hz i fun h ↦ hi.not_ge h.1⟩,
    b, (isLE_iff _ _).mpr fun i hi ↦ hz i fun h ↦ hi.not_ge h.2⟩

end AlgebraicGeometry.Scheme.Modules
