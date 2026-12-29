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
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk.FiniteLength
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
  have hb := mapDerivedCategory_map_bijective_linearStalkFunctor_skyscraperResidueField
    hx (K := K) a a (by
      intro i hi
      obtain rfl : i = a := le_antisymm hi.2 hi.1
      infer_instance)
  refine (Equiv.ofBijective _ hb).subsingleton_congr.trans ?_
  exact (derivedStalkSingleSkyscraperIso x a).homFromEquiv.subsingleton_congr.trans
    ((subsingleton_hom_singleFunctor_iff_of_isGE _ _ a).trans
      ((F.mapDerivedCategoryCompHomologyFunctorIso a).app K).homToEquiv.subsingleton_congr)

/-- When the lowest possible cohomology sheaf is coherent with support on
closed points, maps from those points detect whether the sheaf vanishes. -/
theorem isZero_homology_iff_subsingleton_hom_from_skyscraperResidueField
    (a : ℤ) [K.IsGE a]
    [((homologyFunctor _ a).obj K).IsQuasicoherent]
    [((homologyFunctor _ a).obj K).IsFiniteType]
    (hs : ((homologyFunctor _ a).obj K).stalkSupport ⊆ closedPoints X) :
    IsZero ((homologyFunctor _ a).obj K) ↔
      ∀ x : X, IsClosed ({x} : Set X) →
        Subsingleton ((singleFunctor _ a).obj (skyscraperResidueField x) ⟶ K) := by
  let M := (homologyFunctor X.Modules a).obj K
  constructor
  · intro h x _
    exact (subsingleton_hom_singleFunctor_iff_of_isGE _ _ a).mpr ⟨h.eq_of_tgt⟩
  · intro h
    apply (isZero_iff_forall_subsingleton_stalk M).mpr
    intro x
    by_contra! hne
    have hx : IsClosed ({x} : Set X) := hs (mem_stalkSupport.mpr hne)
    have hlen : IsFiniteLength (X.presheaf.stalk x) (M.presheaf.stalk x) := by
      apply M.isFiniteLength_stalk_of_forall_specializes
      intro y hy he
      have hy' : IsClosed ({y} : Set X) := hs (mem_stalkSupport.mpr hy)
      exact (Set.mem_singleton_iff.mp (hy'.closure_eq ▸ specializes_iff_mem_closure.mp he)).symm
    have : IsArtinian (X.presheaf.stalk x) ((linearStalkFunctor x).obj M) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2
    have hz := (ModuleCat.isZero_iff_subsingleton_hom_residueField
      ((linearStalkFunctor x).obj M)).mpr
      ((subsingleton_hom_from_skyscraperResidueField_iff_of_isGE hx a).mp (h x hx))
    exact not_nontrivial_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp hz) hne

end AlgebraicGeometry.Scheme.Modules
