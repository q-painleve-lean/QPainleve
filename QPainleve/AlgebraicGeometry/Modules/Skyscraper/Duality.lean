/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Bounded
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
public import Mathlib.RingTheory.RegularLocalRing.Defs
import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointDuality.Perfect
import QPainleve.AlgebraicGeometry.Modules.Perfect.Stalk
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Derived
import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Source

/-!
# Complementary vanishing at a regular closed point

The base field is needed only on the local ring. In particular no linear
structure on the entire derived category of sheaves is required.
-/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [IsLocallyNoetherian X]
  {x : X} [IsRegularLocalRing (X.presheaf.stalk x)] {d : ℕ}
  (k : Type*) [Field k] [Algebra k (X.presheaf.stalk x)]
  [Module.Finite k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
  {K : DerivedCategory X.Modules}

local notation "P" =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

include k in
/-- At a regular closed point with finite residue extension, maps to the
point in degree `n` vanish exactly when maps from it in degree `d - n`
vanish, where `d` is the local dimension. -/
theorem subsingleton_hom_to_iff_from_skyscraperResidueField_shift
    (hx : IsClosed ({x} : Set X)) (hd : ringKrullDim (X.presheaf.stalk x) = d)
    (hK : isPerfect X K) (hs : IsCompact (cohomologySupport K)) (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔ Subsingleton (P ⟶ K⟦(d : ℤ) - n⟧) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  obtain ⟨⟨a, ha⟩, -⟩ := bounded_of_isPerfect_of_isCompact_cohomologySupport hK hs
  have he := subsingleton_hom_from_skyscraperResidueField_shift_iff (K := K) hx a
    ((d : ℤ) - n) (fun i _ ↦ DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) i)
  refine (subsingleton_hom_skyscraperResidueField_shift_iff x K n).trans (Iff.trans ?_ he.symm)
  exact IsRegularLocalRing.subsingleton_hom_shift_residueField_iff hd k
    (isPerfect_linearStalkFunctor_obj x hK) n

end AlgebraicGeometry.Scheme.Modules
