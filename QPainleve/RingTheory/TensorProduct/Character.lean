/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.IsTensorProduct.Pushout
public import Mathlib.Algebra.Category.Ring.Constructions
import QPainleve.RingTheory.Ideal.Section
import TauCeti.RingTheory.FiniteType.EqualizerIdeal

/-!
# Base change of algebra characters along pushouts

A section of an affine morphism pulls back along every change of base.
Its defining ideal extends without any flatness condition. We work with
a pushout rather than a fixed tensor product presentation so the same
formulas apply to towers of changes of rings.
-/

public noncomputable section

universe u

namespace Algebra.IsPushout

section Semiring

variable (R A S B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring S] [CommSemiring B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

variable {R A} in
/-- The character of the pullback of a section. -/
def baseChangeCharacter (χ : A →ₐ[R] R) : B →ₐ[S] S :=
  lift S ((Algebra.ofId R S).comp χ)

@[simp]
theorem baseChangeCharacter_algebraMap (χ : A →ₐ[R] R) (a : A) :
    baseChangeCharacter S B χ (algebraMap A B a) = algebraMap R S (χ a) :=
  lift_algebraMap ((Algebra.ofId R S).comp χ) a

/-- The identity change of base fixes the character. -/
@[simp]
theorem baseChangeCharacter_self (χ : A →ₐ[R] R) : baseChangeCharacter R A χ = χ := by
  ext a
  exact baseChangeCharacter_algebraMap R A R A χ a

/-- Composition of arbitrary changes of base sends characters to the
same character as the direct change of base. -/
theorem baseChangeCharacter_comp
    (T C : Type*) [CommSemiring T] [CommSemiring C] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra R C] [Algebra S C] [Algebra A C] [Algebra B C] [Algebra T C]
    [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
    [IsScalarTower S B C] [IsScalarTower S T C] [Algebra.IsPushout S B T C]
    [Algebra.IsPushout R A T C] (χ : A →ₐ[R] R) :
    baseChangeCharacter T C (baseChangeCharacter S B χ) = baseChangeCharacter T C χ := by
  apply algHom_ext' (R := R) (S := A)
  ext a
  change baseChangeCharacter T C _ (algebraMap A C a) =
    baseChangeCharacter T C χ (algebraMap A C a)
  rw [baseChangeCharacter_algebraMap R A T C, IsScalarTower.algebraMap_apply A B C,
    baseChangeCharacter_algebraMap, baseChangeCharacter_algebraMap,
    IsScalarTower.algebraMap_apply R S T]

end Semiring

/-- The pullback square of the sections themselves is also a pushout
of the corresponding commutative rings. -/
theorem isPushout_baseChangeCharacter {R A S B : Type u}
    [CommRing R] [CommRing A] [CommRing S] [CommRing B]
    [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
    [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]
    (χ : A →ₐ[R] R) :
    CategoryTheory.IsPushout (CommRingCat.ofHom χ.toRingHom)
      (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (baseChangeCharacter S B χ).toRingHom) := by
  refine CategoryTheory.IsPushout.of_left ?_ ?_ (CommRingCat.isPushout_iff_isPushout.mpr
    (inferInstance : Algebra.IsPushout R A S B))
  · simp only [← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
      AlgHom.comp_algebraMap]
    exact CategoryTheory.IsPushout.of_id_fst
  · ext a
    exact (baseChangeCharacter_algebraMap R A S B χ a).symm

variable (R A S B : Type*) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

/-- The ideal cutting out the pulled back character is the extension
of the original ideal, including over nonreduced bases. -/
theorem ker_baseChangeCharacter (χ : A →ₐ[R] R) :
    RingHom.ker (baseChangeCharacter S B χ).toRingHom =
      (RingHom.ker χ.toRingHom).map (algebraMap A B) := by
  have hs : Algebra.adjoin R (Set.univ : Set A) = ⊤ := Algebra.adjoin_univ R A
  have he := χ.map_ker_eq_span_sub (IsScalarTower.toAlgHom R A B) hs
  refine ((baseChangeCharacter S B χ).ker_eq_span_image_sub_algebraMap_of_adjoin_eq_top
    (adjoin_image_eq_top (R' := S) (S' := B) hs)).trans ?_
  rw [Set.image_image]
  simpa only [baseChangeCharacter_algebraMap, ← IsScalarTower.algebraMap_apply R S B] using! he.symm

end Algebra.IsPushout
