/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Source
public import QPainleve.Algebra.Homology.DerivedCategory.Homology.Bottom
public import QPainleve.Algebra.Category.ModuleCat.ResidueField
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.ClosedPoints
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-! # Closed points detect the lowest cohomology on zero-dimensional support -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

variable [IsLocallyNoetherian X] {K : DerivedCategory X.Modules}

/-- In the bottom degree, the maps from a closed point vanish precisely when
there are no maps from its residue field to the cohomology stalk. -/
theorem subsingleton_hom_from_skyscraperResidueField_iff_of_isGE
    {x : X} (hx : IsClosed ({x} : Set X)) (a : ℤ) [K.IsGE a]
    [((homologyFunctor _ a).obj K).IsQuasicoherent] :
    Subsingleton ((singleFunctor _ a).obj (skyscraperResidueField x) ⟶ K) ↔
      Subsingleton (ModuleCat.of (X.presheaf.stalk x)
        (IsLocalRing.ResidueField (X.presheaf.stalk x)) ⟶
          (linearStalkFunctor x).obj ((homologyFunctor _ a).obj K)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  let F := linearStalkFunctor x
  have := F.mapDerivedCategory.isGE_obj TStructure.t TStructure.t K a
  have hK : ∀ i ∈ Set.Icc a a, ((homologyFunctor _ i).obj K).IsQuasicoherent := by
    simp only [Set.Icc_self, Set.mem_singleton_iff, forall_eq]
    infer_instance
  refine (homFromSkyscraperResidueFieldAddEquiv hx a a hK).toEquiv.subsingleton_congr.trans ?_
  exact (subsingleton_hom_singleFunctor_iff_of_isGE _ _ a).trans
    ((F.mapDerivedCategoryCompHomologyFunctorIso a).app K).homToEquiv.subsingleton_congr

/-- When the lowest possible cohomology sheaf is coherent with support on
closed points, maps from those points detect whether the sheaf vanishes. -/
theorem isZero_homology_iff_subsingleton_hom_from_skyscraperResidueField
    (a : ℤ) [K.IsGE a]
    [((homologyFunctor _ a).obj K).IsQuasicoherent]
    [((homologyFunctor _ a).obj K).IsFiniteType]
    (hs : ((homologyFunctor _ a).obj K).stalkSupport ⊆ closedPoints X) :
    IsZero ((homologyFunctor _ a).obj K) ↔
      ∀ x ∈ ((homologyFunctor _ a).obj K).stalkSupport,
        Subsingleton ((singleFunctor _ a).obj (skyscraperResidueField x) ⟶ K) := by
  let M := (homologyFunctor X.Modules a).obj K
  constructor
  · intro h x _
    exact (subsingleton_hom_singleFunctor_iff_of_isGE _ _ a).mpr ⟨h.eq_of_tgt⟩
  · intro h
    let M := (homologyFunctor X.Modules a).obj K
    have := subsingleton_hom_of_stalkSupport_subset_closedPoints (M := M) hs
      fun x hx ↦ (subsingleton_hom_from_skyscraperResidueField_iff_of_isGE
        (hs hx) a).mp (h x hx)
    exact (IsZero.iff_id_eq_zero M).mpr (Subsingleton.elim _ _)

/-- Maps from the skyscraper at a closed point to all shifts below `a`
vanish exactly when the stalk of the lowest possible cohomology sheaf
has zero socle at that point. -/
theorem forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isGE
    {x : X} (hx : IsClosed ({x} : Set X)) (a : ℤ) [K.IsGE (a - 1)]
    [((homologyFunctor _ (a - 1)).obj K).IsQuasicoherent] :
    (∀ n < a, Subsingleton ((singleFunctor _ 0).obj (skyscraperResidueField x) ⟶ K⟦n⟧)) ↔
      Subsingleton (ModuleCat.of (X.presheaf.stalk x)
        (IsLocalRing.ResidueField (X.presheaf.stalk x)) ⟶
          (linearStalkFunctor x).obj ((homologyFunctor _ (a - 1)).obj K)) := by
  rw [forall_subsingleton_hom_singleFunctor_shift_iff_of_isGE,
    ← subsingleton_hom_singleFunctor_iff_of_isGE,
    subsingleton_hom_from_skyscraperResidueField_iff_of_isGE hx]

end AlgebraicGeometry.Scheme.Modules
