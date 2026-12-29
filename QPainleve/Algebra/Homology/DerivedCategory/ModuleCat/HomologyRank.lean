/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # A finite projective cohomology group of specified rank -/

public section

open CategoryTheory

namespace DerivedCategory

universe u v w

/-- Only the cohomology group in degree `d` is constrained. We allow
the module carrier and the ground ring to live in different universes. -/
def homologyFiniteProjectiveOfRank (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)] (d : ℤ) (r : ℕ) :
    ObjectProperty (DerivedCategory (ModuleCat.{v} R)) :=
  fun X ↦ Module.Finite R ((homologyFunctor (ModuleCat R) d).obj X) ∧
    Module.Projective R ((homologyFunctor (ModuleCat R) d).obj X) ∧
      ∀ p : PrimeSpectrum R,
        Module.rankAtStalk ((homologyFunctor (ModuleCat R) d).obj X) p = r

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

theorem homologyFiniteProjectiveOfRank_iff {d : ℤ} {r : ℕ}
    {X : DerivedCategory (ModuleCat.{v} R)} :
    homologyFiniteProjectiveOfRank R d r X ↔
      Module.Finite R ((homologyFunctor (ModuleCat R) d).obj X) ∧
      Module.Projective R ((homologyFunctor (ModuleCat R) d).obj X) ∧
      ∀ p : PrimeSpectrum R,
        Module.rankAtStalk ((homologyFunctor (ModuleCat R) d).obj X) p = r := Iff.rfl

instance (d : ℤ) (r : ℕ) :
    (homologyFiniteProjectiveOfRank R d r).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    obtain ⟨hf, hp, hr⟩ := h
    let E := ((homologyFunctor (ModuleCat R) d).mapIso e).toLinearEquiv
    exact ⟨Module.Finite.equiv E, Module.Projective.of_equiv E,
      fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv E) p).symm.trans (hr p)⟩

end DerivedCategory
