/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import TauCeti.Algebra.MonoidAlgebra.CharacterTwist

/-!
# Character twists on affine monoid schemes

The character action on an additive monoid algebra induces an action on its spectrum.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace AddMonoidAlgebra

/-- On the affine monoid scheme, composing two character twists multiplies the characters. -/
theorem specMap_charTwist_comp {R M : Type*} [CommRing R] [AddCommMonoid M]
    (χ ψ : Multiplicative M →* Rˣ) :
    Spec.map (CommRingCat.ofHom (charTwist χ).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (charTwist ψ).toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom (charTwist (χ * ψ)).toAlgHom.toRingHom) := by
  rw [← Spec.map_comp, Spec.map_inj]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact charTwist_charTwist _ _ x

/-- Translation on an affine monoid scheme distinguishes characters, even over
rings with nilpotents. -/
theorem specMap_charTwist_injective {R M : Type*} [CommRing R] [AddCommMonoid M] :
    Function.Injective (fun χ : Multiplicative M →* Rˣ ↦
      Spec.map (CommRingCat.ofHom (charTwist χ).toAlgHom.toRingHom)) := by
  intro χ ψ h
  rw [Spec.map_inj] at h
  apply MonoidHom.ext
  intro m
  apply Units.ext
  have he : charTwist χ (single m.toAdd 1) = charTwist ψ (single m.toAdd 1) :=
    congrArg (fun f ↦ f.hom (single m.toAdd 1)) h
  rw [charTwist_single, charTwist_single, mul_one, mul_one] at he
  exact single_right_inj.mp he

end AddMonoidAlgebra
