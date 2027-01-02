/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Fiber.Invariants
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Hilbert

/-!
# Recovering rank and degree from successive twists

Both invariants are locally constant even over a nonreduced base. A
single pair of finite projective modules recovers them simultaneously
at all primes, without a Noetherian hypothesis.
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
local notation "r(" n ")" => rankAtStalk (R := R) M(n)

/-- The Hilbert polynomial computes all stalk ranks with one bound on the twist. -/
theorem eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add :
    ∀ᶠ n : ℤ in atTop, ∀ p : PrimeSpectrum R,
      (r(n) p : ℤ) = fiberDegree E p + fiberRank E p * (n + 1) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E,
    eventually_finrank_tensorProduct_cohomology_zero_eq_degree_add E] with n hn h
  obtain ⟨_, _, -⟩ := hn
  intro p
  let K := p.asIdeal.ResidueField
  let x := genericPoint (projectiveLine K)
  rw [rankAtStalk_eq, fiberDegree_eq, fiberRank_eq E p x]
  have he := h K x
  rw [FiniteLocallyFreeSheaf.rank_pullback_apply] at he
  exact he

/-- The sections of a bundle whose twist by one is the given bundle have
eventual rank equal to the fibre degree plus the twist times the fibre rank. -/
theorem eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add_of_iso
    {B : (projectiveLine R).Modules} (g : B ⊗ 𝒪(R,1) ≅ E.obj) :
    ∀ᶠ n : ℤ in atTop, ∀ x : PrimeSpectrum R,
      (rankAtStalk (R := R) (Cohomology (B ⊗ 𝒪(R,n)) 0) x : ℤ) =
        fiberDegree E x + fiberRank E x * n := by
  have ht : Tendsto (fun n : ℤ ↦ n - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  filter_upwards [ht.eventually (eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E)]
    with n hn
  let h : E.obj ⊗ 𝒪(R,n - 1) ≅ B ⊗ 𝒪(R,n) :=
    whiskerRightIso g.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (Proj.twistingSheaf.tensorObjIso (coord R) (coord_mem R)
        (iSup_basicOpen_coord_eq_top R) 1 (n - 1)) ≪≫
      eqToIso (congrArg (fun z ↦ B ⊗ 𝒪(R,z)) (show 1 + (n - 1) = n by omega))
  intro x
  rw [← rankAtStalk_eq_of_equiv (cohomologyBaseLinearEquivOfIso R h 0)]
  simpa only [sub_add_cancel] using hn x

/-- The rise in the rank of the section module from one twist to the next
is precisely the bundle rank. -/
theorem eventually_rankAtStalk_cohomology_zero_add_one :
    ∀ᶠ n : ℤ in atTop, ∀ p : PrimeSpectrum R,
      r(n + 1) p = r(n) p + fiberRank E p := by
  have he := eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E
  filter_upwards [he, (tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually he]
    with n hn hn'
  intro p
  apply Nat.cast_injective (R := ℤ)
  simp only [id_eq] at hn'
  rw [Int.natCast_add, hn p, hn' p, mul_add _ (n + 1),
    mul_one, add_assoc]

/-- Recover both fibre invariants simultaneously from the two locally
constant rank functions of successive section modules. -/
theorem eventually_fiberRank_and_fiberDegree_eq :
    ∀ᶠ n : ℤ in atTop, ∀ p : PrimeSpectrum R,
      fiberRank E p = r(n + 1) p - r(n) p ∧
      fiberDegree E p = (r(n) p : ℤ) - (↑(r(n + 1) p) - ↑(r(n) p)) * (n + 1) := by
  filter_upwards [eventually_rankAtStalk_cohomology_zero_add_one E,
    eventually_rankAtStalk_cohomology_zero_eq_fiberDegree_add E] with n hn h
  intro p
  rw [hn p, Nat.add_sub_cancel_left, Nat.cast_add, add_sub_cancel_left, h p, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

private theorem eventually_isLocallyConstant_rankAtStalk :
    ∀ᶠ n : ℤ in atTop, IsLocallyConstant r(n) := by
  filter_upwards [eventually_finite_projective_cohomology_zero_and_baseChange R E] with n hn
  obtain ⟨_, _, -⟩ := hn
  have := finitePresentation_of_projective R M(n)
  exact isLocallyConstant_rankAtStalk

/-- The rank and degree stratification on the base is locally constant. -/
theorem isLocallyConstant_fiberRank_prod_fiberDegree :
    IsLocallyConstant (fun p ↦ (fiberRank E p, fiberDegree E p)) := by
  have he := eventually_isLocallyConstant_rankAtStalk E
  obtain ⟨n, hn, hn', hf⟩ := (he.and
    (((tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually he).and
      (eventually_fiberRank_and_fiberDegree_eq E))).exists
  have h : IsLocallyConstant (fun p ↦ (r(n) p, r(n + 1) p)) := hn.prodMk hn'
  let g : ℕ × ℕ → ℕ × ℤ := fun t ↦
    (t.2 - t.1, (t.1 : ℤ) - (↑t.2 - ↑t.1) * (n + 1))
  have eq : (fun p ↦ (fiberRank E p, fiberDegree E p)) =
      g ∘ (fun p ↦ (r(n) p, r(n + 1) p)) :=
    funext fun p ↦ Prod.ext (hf p).1 (hf p).2
  exact eq.symm ▸ h.comp g

/-- The rank on the fibres varies locally constantly with the base point. -/
theorem isLocallyConstant_fiberRank : IsLocallyConstant (fiberRank E) :=
  (isLocallyConstant_fiberRank_prod_fiberDegree E).comp Prod.fst

/-- The degree on the fibres varies locally constantly with the base point. -/
theorem isLocallyConstant_fiberDegree : IsLocallyConstant (fiberDegree E) :=
  (isLocallyConstant_fiberRank_prod_fiberDegree E).comp Prod.snd

end TauCeti.AlgebraicGeometry.projectiveLine
