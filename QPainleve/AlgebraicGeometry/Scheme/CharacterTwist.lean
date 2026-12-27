/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import QPainleve.Algebra.MonoidAlgebra.CharacterTwist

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
  apply charTwist_injective
  exact AlgEquiv.ext fun x ↦ congrArg (fun f ↦ f.hom x) h

end AddMonoidAlgebra
