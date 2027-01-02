/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Hilbert
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange

/-! # Base change for the rank and degree on projective-line fibres -/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalLeftAction Module TensorProduct Filter
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R))

local notation "𝒪(" A "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) n
local notation "M(" n ")" => Cohomology (E.obj ⊗ 𝒪(R,n)) 0
local notation "Eₛ(" S ")" =>
  Functor.obj (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R S)) E

local notation "r(" n ")" => rankAtStalk (R := R) M(n)

/-- The rank of the section module of a high twist commutes with every
coefficient change, with the same bound on the twist. -/
theorem eventually_rankAtStalk_cohomology_zero_pullback :
    ∀ᶠ n : ℤ in atTop, ∀ (S : Type u) [CommRing S] [Algebra R S] (q : PrimeSpectrum S),
      rankAtStalk (Cohomology ((Eₛ(S)).obj ⊗ 𝒪(S,n)) 0) q =
        r(n) (PrimeSpectrum.comap (algebraMap R S) q) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E] with n hn
  obtain ⟨_, _, -, hs⟩ := hn
  intro S _ _ q
  let e := (LinearEquiv.ofBijective _ (hs S).1).trans
    (cohomologyBaseLinearEquivOfIso S (pullbackTensorTwistingSheafIso R S E.obj n) 0)
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, ← rankAtStalk_eq_of_equiv e,
    rankAtStalk_baseChange]

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The degree on the fibres commutes with arbitrary change of base. -/
@[simp]
theorem fiberDegree_pullback (q : PrimeSpectrum S) :
    fiberDegree Eₛ(S) q = fiberDegree E (PrimeSpectrum.comap (algebraMap R S) q) := by
  obtain ⟨n, hn, h, h'⟩ := ((eventually_rankAtStalk_cohomology_zero_pullback E).and
    ((eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E).and
      (eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add Eₛ(S)))).exists
  have he := h' q
  rw [hn S q, h, fiberRank_pullback] at he
  exact (add_right_cancel he).symm

local notation "p(" K ")" => PrimeSpectrum.comap (algebraMap R K) (⊥ : PrimeSpectrum K)

variable (K : Type u) [Field K] [Algebra R K]

/-- At every field-valued point, the fibre rank equals the rank at
any point of the line after scalar extension. -/
theorem fiberRank_comap_bot (x : projectiveLine K) :
    fiberRank E p(K) = (Eₛ(K)).rank x := by
  rw [← fiberRank_pullback, ← Subsingleton.elim ((projectiveLine K ↘ Spec (.of K)) x)
    (⊥ : PrimeSpectrum K), fiberRank_apply]

/-- At every field-valued point, the fibre degree equals the degree
after scalar extension to that field. -/
theorem fiberDegree_comap_bot :
    fiberDegree E p(K) = FiniteLocallyFreeSheaf.degree K Eₛ(K) := by
  let x := genericPoint (projectiveLine K)
  obtain ⟨n, ⟨_, _, -⟩, h, h'⟩ :=
    ((eventually_finite_projective_cohomology_zero_and_baseChange R E).and
      ((eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E).and
        (eventually_finrank_tensorProduct_cohomology_zero_eq_degree_add E))).exists
  have he := h p(K)
  rw [← rankAtStalk_baseChange, rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Nat.cast_id, h' K x, fiberRank_comap_bot E K x] at he
  exact (add_right_cancel he).symm

/-- The Euler characteristic of a field fibre is the fibre degree of
the original bundle twisted by one. -/
theorem eulerCharBelow_pullback_eq_fiberDegree_twist_one :
    eulerCharBelow K (projectiveLine K) ((pullback (baseChangeProjection R K)).obj E.obj) 2 =
      fiberDegree ((ObjectProperty.FullSubcategory.mk 𝒪(R,1) inferInstance :
        InvertibleSheaf (projectiveLine R)) ⊙ₗ E) p(K) := by
  rw [fiberDegree_comap_bot, ← FiniteLocallyFreeSheaf.pullback_obj_obj,
    eulerCharBelow_eq_degree_twist_one]
  refine FiniteLocallyFreeSheaf.degree_congr K ?_
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact (tensorIso (pullbackBaseChangeProjectionTwistingSheafIso R K 1).symm
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (baseChangeProjection R K) E))) ≪≫
      Functor.Monoidal.μIso (pullback (baseChangeProjection R K)) 𝒪(R,1) E.obj

end TauCeti.AlgebraicGeometry.projectiveLine
