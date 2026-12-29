/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Homology.EulerSum

/-!
# Transport of cohomological Euler sums by exact functors

A bounded source gives a finite sum. For an injective coefficient map, even an
infinite support stays infinite, so the zero convention for `finsum` is respected.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe w w'

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    {G H : Type*} [AddCommGroup G] [AddCommGroup H] {v : C → G} {u : D → H}
    {K : DerivedCategory C}

/-- Values vanishing on zero objects have finite support on bounded cohomology. -/
theorem hasFiniteSupport_homologyEulerSum
    (hz : ∀ {M}, IsZero M → v M = 0) (hb : TStructure.t.bounded K) :
    Function.HasFiniteSupport
      (fun i : ℤ ↦ (i.negOnePow : ℤ) • v ((homologyFunctor C i).obj K)) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb
  have : K.IsGE a := ha
  have : K.IsLE b := hb
  refine (Finset.Icc a b).finite_toSet.subset fun i hi ↦ ?_
  by_contra hn
  exact hi ((congrArg ((i.negOnePow : ℤ) • ·)
    (hz (isZero_homologyFunctor_obj_of_notMem_Icc K a b hn))).trans (smul_zero _))

/-- An exact functor intertwining the two invariants on cohomology intertwines
their Euler sums when the sum has finite support or the coefficient map is injective. -/
theorem homologyEulerSum_mapDerivedCategory_obj
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (g : G →+ H) (hu : ∀ {A B}, (A ≅ B) → u A = u B)
    (h : ∀ i, u (F.obj ((homologyFunctor C i).obj K)) = g (v ((homologyFunctor C i).obj K)))
    (hs : Function.HasFiniteSupport
      (fun i : ℤ ↦ (i.negOnePow : ℤ) • v ((homologyFunctor C i).obj K)) ∨ Function.Injective g) :
    homologyEulerSum u (F.mapDerivedCategory.obj K) = g (homologyEulerSum v K) := by
  rw [homologyEulerSum_def, homologyEulerSum_def]
  have hm := hs.elim (fun h ↦ g.map_finsum h) (fun h ↦ g.map_finsum_of_injective h _)
  rw [hm]
  refine finsum_congr fun i ↦ ?_
  have e : (homologyFunctor D i).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((homologyFunctor C i).obj K) := (F.mapDerivedCategoryCompHomologyFunctorIso i).app K
  rw [hu e, h, map_zsmul]

end DerivedCategory
