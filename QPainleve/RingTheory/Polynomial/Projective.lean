/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Polynomial.Projective
import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Projective modifications on a localized affine line

Localize a length-one projective presentation over the polynomial ring.
Comparison of kernels then gives projectivity for a modification with a
base-projective quotient, with no freeness assumption on the ambient bundle.
-/

public section

open Polynomial Module LinearMap TensorProduct

section

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R[X] A] [IsScalarTower R R[X] A] (S : Submonoid R[X]) [IsLocalization S A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module R N] [IsScalarTower R A N]

include S

/-- On a localized affine line, the kernel of a surjection from a
projective module onto a module projective over the base is projective. -/
theorem LinearMap.projective_ker_of_projective_localization_polynomial
    [Projective A M] [Projective R N] (f : M →ₗ[A] N) (hf : Function.Surjective f) :
    Projective A (ker f) := by
  let : Module R[X] N := Module.compHom N (algebraMap R[X] A)
  let : IsScalarTower R[X] A N := IsScalarTower.of_compHom R[X] A N
  have := IsScalarTower.to₁₂₄ R R[X] A N
  let g := (LinearMap.id : N →ₗ[R] N).liftBaseChange R[X]
  have hg : Function.Surjective g :=
    liftBaseChange_surjective R[X] (l := (LinearMap.id : N →ₗ[R] N)) Function.surjective_id
  have : Projective R ((R[X] ⊗[R] N) ⧸ ker g) :=
    Projective.of_equiv ((g.quotKerEquivOfSurjective hg).symm.restrictScalars R)
  have := TauCeti.Polynomial.projective_of_projective_quotient (ker g)
  have := isLocalizedModule_id S N A
  let e := (IsLocalizedModule.isBaseChange S A (LinearMap.id : N →ₗ[R[X]] N)).equiv
  let p := e.toLinearMap ∘ₗ g.baseChange A
  have : Flat R[X] A := IsLocalization.flat A S
  have : Projective A (ker p) := by
    rw [show ker p = (ker g).baseChange A by
      dsimp only [p]
      rw [ker_comp_of_ker_eq_bot _ (LinearEquiv.ker e), ker_baseChange]]
    exact Projective.of_equiv ((ker g).baseChangeEquivOfInjective
      (Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)))
  have hp : Function.Surjective p := e.surjective.comp (baseChange_surjective A hg)
  exact f.projective_ker_of_range_eq p ((range_eq_top.mpr hf).trans (range_eq_top.mpr hp).symm)

/-- Finite presentation over the coefficients suffices for finite
presentation over any localization of the polynomial ring. -/
theorem Module.FinitePresentation.localization_polynomial [FinitePresentation R N] :
    FinitePresentation A N := by
  let : Module R[X] N := Module.compHom N (algebraMap R[X] A)
  let : IsScalarTower R[X] A N := IsScalarTower.of_compHom R[X] A N
  have := IsScalarTower.to₁₂₄ R R[X] A N
  have := FinitePresentation.polynomial_of_finitePresentation R N
  have := isLocalizedModule_id S N A
  exact FinitePresentation.of_isBaseChange (LinearMap.id : N →ₗ[R[X]] N)
    (IsLocalizedModule.isBaseChange S A _)

end

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R[X] A] [IsScalarTower R R[X] A] (S : Submonoid R[X]) [IsLocalization S A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

include S

/-- A modification on a localized affine line preserves finite projectivity
when its quotient is finitely presented there and projective over the base. -/
theorem finite_projective_of_le_localization_polynomial_of_finitePresentation {U V : Submodule A M}
    (h : V ≤ U) [Module.Finite A U] [Projective A U]
    [Module.FinitePresentation A (U ⧸ V.comap U.subtype)] [Projective R (U ⧸ V.comap U.subtype)] :
    Module.Finite A V ∧ Projective A V := by
  let L := V.comap U.subtype
  have : Module.Finite A (ker L.mkQ) := .of_fg (FinitePresentation.fg_ker _ L.mkQ_surjective)
  have := L.mkQ.projective_ker_of_projective_localization_polynomial S L.mkQ_surjective
  let e := (LinearEquiv.ofEq _ _ (ker_mkQ L)).trans (comapSubtypeEquivOfLe h)
  exact ⟨Module.Finite.equiv e, Projective.of_equiv e⟩

/-- Modifying a finite projective module on an open part of the affine
line by a finite projective quotient over the base preserves finite
projectivity. The quotient need not be supported on a split divisor. -/
theorem finite_projective_of_le_localization_polynomial {U V : Submodule A M}
    (h : V ≤ U) [Module.Finite A U] [Projective A U]
    [Module.Finite R (U ⧸ V.comap U.subtype)] [Projective R (U ⧸ V.comap U.subtype)] :
    Module.Finite A V ∧ Projective A V := by
  let L := V.comap U.subtype
  have := finitePresentation_of_projective R (U ⧸ L)
  have := FinitePresentation.localization_polynomial (A := A) (N := U ⧸ L) S
  exact finite_projective_of_le_localization_polynomial_of_finitePresentation S h

end Submodule
