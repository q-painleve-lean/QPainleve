/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Pushout
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.LineRepresentation.Criterion

/-!
# Geometric reconstruction after arbitrary change of base

For an algebra flat over the base, the derived pullback along the change
of coefficient algebras really does compute the change of line representation.
The geometric test only involves points of the new base. In particular,
a complex can pass the test there without being a line over the old base.
-/

public noncomputable section

open CategoryTheory TauCeti ModuleCat
open TauCeti.DerivedDeRham

universe u w w' w₁ w₂

namespace DerivedCategory

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [HasDerivedCategory.{w₁} (ModuleCat.{u} S)] [HasDerivedCategory.{w₂} (ModuleCat.{u} B)]
  (j : ℤ)

local notation "F" => ModuleCat.restrictScalars (algebraMap R A)
local notation "J" => singleFunctor (ModuleCat B) j
local notation "T" => derivedExtendScalars (algebraMap A B)

variable [Module.Flat R A]

/-- Geometric reconstruction after an arbitrary affine change of base,
assuming only perfection on the original base and flatness of its algebra. -/
theorem existsUnique_character_derivedExtendScalars_iff_geometric
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsPerfect R ((F).mapDerivedCategory.obj K)) :
    (∃! χ : B →ₐ[S] S, ∃ L : ModuleCat.{u} S, Module.Invertible S L ∧
      Nonempty ((T).obj K ≅ (J).obj ((restrictScalars χ.toRingHom).obj L))) ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (g : S →+* k) (i : ℤ),
        ((F).mapDerivedCategory.obj K).fieldHomologyRank (g.comp (algebraMap R S)) i =
          if i = j then 1 else 0 := by
  refine (singleDegreeProperty_one_restrictScalars_iff_existsUnique S ((T).obj K) j).symm.trans ?_
  refine ((singleDegreeProperty S j 1).prop_iff_of_iso
    ((derivedRestrictExtendPushoutIso R A S B).app K)).symm.trans ?_
  rw [singleDegreeProperty_iff]
  simpa only [Nat.cast_one, Functor.comp_obj] using
    ((F).mapDerivedCategory.obj K).exists_single_projective_iff_geometric (algebraMap R S) hK j 1

end DerivedCategory
