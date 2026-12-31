/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Uniform
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange

/-!
# The Hilbert function of bundles over a relative projective line

The bound on the twist is chosen once over the original ring. The rank
of the resulting module of sections at a prime evaluates the Hilbert
polynomial on every field over that prime.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Module TensorProduct Filter AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R))

local notation "𝒪(" A "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) n
local notation "M(" n ")" => Cohomology (E.obj ⊗ 𝒪(R,n)) 0
local notation "Eₛ(" S ")" =>
  Functor.obj (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R S)) E

/-- For every sufficiently high twist, the number of sections on any
field fibre is computed by the degree and rank on that fibre. -/
theorem eventually_finrank_tensorProduct_cohomology_zero_eq_degree_add :
    ∀ᶠ n : ℤ in atTop, ∀ (K : Type u) [Field K] [Algebra R K] (x : projectiveLine K),
      (finrank K (K ⊗[R] M(n)) : ℤ) = FiniteLocallyFreeSheaf.degree K Eₛ(K) +
        (Eₛ(K)).rank x * (n + 1) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E] with n hn
  intro K _ _ x
  obtain ⟨hb, h₁⟩ := hn.2.2.2 K
  let e := pullbackTensorTwistingSheafIso R K E.obj n
  let c := LinearEquiv.ofBijective _ hb
  have he := c.finrank_eq.trans (cohomologyBaseLinearEquivOfIso K e 0).finrank_eq
  have hs := (subsingleton_cohomology_congr e 1).mp h₁
  have rr := finrank_cohomology_tensor_sub
    ((Eₛ(K)).toFixedRank (x := x) rfl) n
  rw [← FiniteLocallyFreeSheaf.degree_obj, FiniteLocallyFreeSheaf.toFixedRank_obj,
    FiniteLocallyFreeSheaf.pullback_obj_obj, finrank_zero_of_subsingleton (M := Cohomology
      ((pullback (baseChangeProjection R K)).obj E.obj ⊗ 𝒪(K,n)) 1), Nat.cast_zero, sub_zero] at rr
  rw [he]
  exact rr

end TauCeti.AlgebraicGeometry.projectiveLine
