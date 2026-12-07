/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
public import Mathlib.RingTheory.Binomial
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct

/-!
# Euler characteristics of twists on projective space

On projective space of positive dimension `d`, the Euler characteristic of `𝒪(m)` is the
integer binomial coefficient `Ring.choose (m + d) d`, for every integer twist `m`. On the
projective plane this gives the quadratic formula used as the starting point for computing
Euler characteristics on blowups of the plane. The structure sheaf of the projective plane
also has vanishing cohomology in positive degrees.

The calculation uses Tau Ceti's Čech computation of the top cohomology, following the Stacks
Project, Lemma 30.8.1 (tag 01XT). Subtracting each negative exponent from `-1` identifies its
monomial basis with ordinary monomials in the complementary degree.
-/

open AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped BigOperators

universe u

namespace Module.Basis

open TauCeti.SymmetricAlgebra Scheme.Modules

section

variable {k M : Type u} [Field k] [AddCommMonoid M] [Module k M]
  {ι : Type*} [Fintype ι]

local notation "𝒜" => homogeneousSubmodule k M

private theorem eulerCharBelow_twistingSheaf_eq_endpoints
    (b : Basis ι k M) (m : ℤ) {n : ℕ} (hn : Fintype.card ι = n + 2) :
    eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (n + 2) =
      (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) +
        (-1) ^ (n + 1) * (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) (n + 1)) : ℤ) := by
  have hbelow (q : ℕ) (hq : q ≤ n) :
      eulerCharBelow k (Proj 𝒜) (Proj.twistingSheaf 𝒜 m) (q + 1) =
        (Module.finrank k (Cohomology (Proj.twistingSheaf 𝒜 m) 0) : ℤ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      have := b.subsingleton_cohomology_twistingSheaf_of_lt_card m (Nat.succ_pos q)
        (by rw [hn]; omega)
      rw [eulerCharBelow_succ, ih (by omega)]
      simp [Module.finrank_zero_of_subsingleton]
  rw [eulerCharBelow_succ, hbelow n le_rfl]

end

end Module.Basis

namespace QPainleve

open Scheme.Modules TauCeti.SymmetricAlgebra

public section

/-- The Euler characteristic of `𝒪(m)` on the projective plane is `(m + 1)(m + 2)/2`,
including negative twists. -/
theorem eulerCharBelow_twistingSheaf_projectivePlane (k : Type u) [Field k] (m : ℤ) :
    eulerCharBelow k (Proj (homogeneousSubmodule k (Fin 3 → k)))
        (Proj.twistingSheaf (homogeneousSubmodule k (Fin 3 → k)) m) 3 =
      (m + 1) * (m + 2) / 2 := by
  rw [(Pi.basisFun k (Fin 3)).eulerCharBelow_twistingSheaf m (n := 1) (Fintype.card_fin 3)]
  have h := Ring.descPochhammer_eq_factorial_smul_choose (m + 2) 2
  rw [← Polynomial.eval_eq_smeval] at h
  norm_num [descPochhammer_succ_right] at h
  have hmul : (m + 1) * (m + 2) = 2 * Ring.choose (m + 2) 2 := by
    convert h using 1
    ring
  rw [hmul]
  norm_num

end

end QPainleve

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.CategoryTheory
open TauCeti.SymmetricAlgebra

variable (k : Type u) [CommRing k]

local notation "𝒮" => homogeneousSubmodule k (Fin 3 → k)
local notation "P" => Proj 𝒮

/-- The projective plane has vanishing structure-sheaf cohomology in positive degrees. -/
public theorem subsingleton_cohomology_trivial_projectivePlane {i : ℕ} (hi : 0 < i) :
    Subsingleton (Cohomology (InvertibleSheaf.trivial P).obj i) := by
  have : Subsingleton (Cohomology (Proj.twistingSheaf 𝒮 0) i) :=
    (Pi.basisFun k (Fin 3)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by decide) hi
  let e := InvertibleSheaf.trivialObjIsoUnit P ≪≫ Proj.unitIsoTwistingSheafZero 𝒮
  exact (cohomologyBaseLinearEquivOfIso k e i).injective.subsingleton

end TauCeti.AlgebraicGeometry
