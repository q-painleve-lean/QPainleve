/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Cohomology
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Localization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.CoefficientMap

/-! # Acyclic twists on polynomial projective space -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Proj

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable (R : Type (max u v)) [CommRing R] (I : Type v)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

private theorem subsingleton_cohomology_twist_of_base_universe_max [Fintype I] {m : ℤ}
    (hm : -(Fintype.card I : ℤ) < m) (hm' : m < 0) (q : ℕ) :
    Subsingleton (Cohomology (twistingSheaf 𝒜 m) q) := by
  classical
  let : (Proj 𝒜).Over (Spec (.of R)) := ⟨toSpecCoeff 𝒜⟩
  let b := Pi.basisFun R I
  refine (b.cohomologyPolynomialTwistingSheafLinearEquiv rfl m q).toEquiv.subsingleton_congr.mpr ?_
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg hm' b
  · exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm hq

end

variable (R : Type u) [CommRing R] (I : Type v)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R

/-- On projective space of dimension `card I - 1`, every twist strictly between the
canonical degree and zero has vanishing cohomology in every degree. -/
theorem subsingleton_cohomology_polynomial_twistingSheaf [Fintype I] {m : ℤ}
    (hm : -(Fintype.card I : ℤ) < m) (hm' : m < 0) (q : ℕ) :
    Subsingleton (Cohomology (twistingSheaf 𝒜 m) q) := by
  -- The symmetric algebra calculation requires the base and the free module
  -- to live in the same universe. Lifting only the coefficients preserves Proj.
  let A := ULift.{v} R
  let e : A ≃+* R := ULift.ringEquiv
  let : Algebra A R := e.toRingHom.toAlgebra
  let f := TauCeti.MvPolynomial.gradedCoeffMap I A R
  have hf : Function.Bijective f := by
    change Function.Bijective f.toRingHom
    rw [TauCeti.MvPolynomial.toRingHom_gradedCoeffMap]
    exact (MvPolynomial.mapEquiv I e).bijective
  let h := HomogeneousIdeal.irrelevant_le_map_of_surjective f hf.surjective
  let π := Proj.map f h
  have : IsClosedImmersion π := isClosedImmersion_map f h hf.surjective
  have := isIso_twistingSheafMap_of_bijective f h hf m
  have hv := subsingleton_cohomology_twist_of_base_universe_max A I hm hm' q
  have := (Scheme.Modules.subsingleton_cohomology_congr (asIso (twistingSheafMap f h m)) q).mp hv
  let c := TauCeti.AlgebraicGeometry.cohomologyPushforwardIso π (twistingSheaf 𝒜 m) q
  exact c.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp this

end AlgebraicGeometry.Proj
