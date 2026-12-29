/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Diagram.Evaluation
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Purity
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Flat
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Layer.Quotient
import QPainleve.RingTheory.Spectrum.Prime.Rank

/-! # Edge quotients of an ordinary cohomology diagram after changing scalars -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u v w

namespace DerivedCategory

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {X : DerivedCategory (J ⥤ ModuleCat.{u} R)} {d : ℤ}

local notation "ev" => evaluation J (ModuleCat R)
local notation "A" => Functor.obj (homologyFunctor (J ⥤ ModuleCat R) d) X

variable {a b : J} {f : a ⟶ b} {r : ℕ}

open TensorProduct

/-- A single-degree cofiber of rank r gives an ordinary quotient bundle
of the same rank for every scalar extension. -/
theorem rank_quotient_range_vertexDiagram_of_trW
    (hf : (singleDegreeProperty R d r).trW (X.vertexDiagram.map f))
    (ha : flatInDegree R d (X.vertexDiagram.obj a))
    (S : Type*) [CommRing S] [Algebra R S] :
    let Q := (S ⊗[R] (A).obj b) ⧸ LinearMap.range (((A).map f).hom.baseChange S)
    Module.Finite S Q ∧ Module.Projective S Q ∧
      ∀ p : PrimeSpectrum S, Module.rankAtStalk Q p = r := by
  obtain ⟨Z, g, δ, hT, hZ⟩ := hf
  obtain ⟨_, h⟩ := singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp hZ
  obtain ⟨hfin, hproj, hr⟩ := homologyFiniteProjectiveOfRank_iff.mp h
  let e := NatTrans.quotientRangeAppHomologyEquiv (f := (ev).map f) (X := X) (d := d)
    hT (ha.isZero_homology _ (by lia)) S
  refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm, fun p ↦ ?_⟩
  refine (congrFun (Module.rankAtStalk_eq_of_equiv e) p).trans ?_
  rw [Module.rankAtStalk_baseChange, hr]

/-- Purity at a vertex is stated on the arrow of the ordinary diagram. -/
theorem isPure_homology_map_of_trW_vertexDiagram
    (hf : (flatInDegree R d).trW (X.vertexDiagram.map f))
    (ha : flatInDegree R d (X.vertexDiagram.obj a)) :
    ((A).map f).hom.IsPure :=
  ((ev).map f).isPure_app_homology_of_trW (X := X) hf ha

end DerivedCategory
