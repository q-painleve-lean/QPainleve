/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Single.Degree
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Right derived functors on acyclic objects placed in an arbitrary degree -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w u' v' w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] (n : ℤ)

/-- Acyclicity alone bounds the derived image of a single object from above. -/
theorem isLE_rightDerivedFunctor_single_of_acyclic (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    (F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)).IsLE n := by
  refine (isLE_iff _ n).mpr fun j hj ↦ ?_
  exact (h ((j - n).toNat - 1)).of_iso
    ((F.rightDerivedFunctorSingleHomologyIso n _ j (by omega)).app M)

variable [PreservesFiniteLimits F]

/-- On an acyclic object in degree `n`, the total right derived functor of
a left exact functor is the ordinary functor in the same degree. -/
def rightDerivedFunctorSingleIsoOfAcyclic (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    F.rightDerivedFunctor.obj ((singleFunctor C n).obj M) ≅
      (singleFunctor D n).obj (F.obj M) := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M h
  exact isoSingleFunctorHomology _ n ≪≫
    (singleFunctor D n).mapIso ((F.rightDerivedFunctorSingleSelfIso n).app M)

/-- The comparison induces the usual identification in the original degree. -/
@[reassoc (attr := simp)]
theorem homologyFunctor_map_rightDerivedFunctorSingleIsoOfAcyclic_hom (M : C)
    (h : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M)) :
    (homologyFunctor D n).map (F.rightDerivedFunctorSingleIsoOfAcyclic n M h).hom ≫
      (singleFunctorCompHomologyFunctorIso D n).hom.app (F.obj M) =
        (F.rightDerivedFunctorSingleSelfIso n).hom.app M := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M h
  exact homologyFunctor_map_isoSingleFunctorHomology_hom_comp
    (Y := F.rightDerivedFunctor.obj ((singleFunctor C n).obj M)) (q := n)
    ((F.rightDerivedFunctorSingleSelfIso n).hom.app M)

/-- Naturality of the comparison between acyclic objects. -/
@[reassoc (attr := simp)]
theorem rightDerivedFunctorSingleIsoOfAcyclic_hom_naturality {M N : C}
    (hM : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj M))
    (hN : ∀ k : ℕ, IsZero ((F.rightDerived (k + 1)).obj N)) (f : M ⟶ N) :
    F.rightDerivedFunctor.map ((singleFunctor C n).map f) ≫
        (F.rightDerivedFunctorSingleIsoOfAcyclic n N hN).hom =
      (F.rightDerivedFunctorSingleIsoOfAcyclic n M hM).hom ≫
        (singleFunctor D n).map (F.map f) := by
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n M hM
  have := F.isLE_rightDerivedFunctor_single_of_acyclic n N hN
  exact ((CommSq.mk (isoSingleFunctorHomology_hom_naturality (q := n)
    (F.rightDerivedFunctor.map ((singleFunctor C n).map f)))).vert_comp
      ((singleFunctor D n).map_commSq
        (CommSq.mk ((F.rightDerivedFunctorSingleSelfIso n).hom.naturality f)))).w

end CategoryTheory.Functor
