/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Type
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Splitting.Grothendieck
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic

/-! # Detecting the trivial and degree-one bundles on the projective line -/

public section

open CategoryTheory Limits MonoidalCategory Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {k : Type u} [Field k] {n : ℕ}

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "P" => projectiveLine k
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d
local notation "Fr" => FiniteLocallyFreeSheaf.FixedRank.free P

/-- Write the standard rank-n bundle as a sum of degree-zero twists. -/
private noncomputable def freeIsoBiproductZero (R : Type u) [CommRing R] (n : ℕ) :
    (FiniteLocallyFreeSheaf.FixedRank.free (projectiveLine R) n).obj.obj ≅
      ⨁ fun _ : Fin n ↦
        Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) 0 :=
  biproduct.uniqueUpToIso _
    (FiniteLocallyFreeSheaf.isBilimitFreeBicone (projectiveLine R) (ULift.{u} (Fin n))) ≪≫
      biproduct.whiskerEquiv Equiv.ulift fun _ ↦ (Proj.unitIsoTwistingSheafZero _).symm

/-- Triviality is equivalent to acyclicity after twisting down by one.
No prior assumption about degree or positive rank is necessary. -/
theorem nonempty_iso_free_iff (E : FiniteLocallyFreeSheaf.FixedRank P n) :
    Nonempty (E.obj.obj ≅ (Fr n).obj.obj) ↔
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 0) = 0 ∧
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 1) = 0 := by
  constructor
  · rintro ⟨e⟩
    simp [finrank_cohomology_tensor_of_split (fun _ : Fin n ↦ 0)
      (e ≪≫ freeIsoBiproductZero k n), twistingSheafCohomologyRankFormula_zero,
      twistingSheafCohomologyRankFormula_one]
  · obtain ⟨d, _, ⟨e⟩⟩ := exists_iso_biproduct_twistingSheaf E
    simp only [finrank_cohomology_tensor_of_split d e, twistingSheafCohomologyRankFormula_zero,
      twistingSheafCohomologyRankFormula_one, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_const]
    rintro ⟨hp, hm⟩
    have hd : d = fun _ ↦ 0 := by
      funext i
      have := hp i
      have := hm i
      omega
    subst d
    exact ⟨e ≪≫ (freeIsoBiproductZero k n).symm⟩

variable (k) in
private noncomputable def positiveModel (n : ℕ) :
    𝒪(1) ⊞ (Fr n).obj.obj ≅ ⨁ fun i : Option (Fin n) ↦ 𝒪(i.elim 1 (fun _ ↦ 0)) :=
  biprod.mapIso (Iso.refl _) (freeIsoBiproductZero k n) ≪≫
    (TauCeti.biproductOptionIso (fun i : Option (Fin n) ↦ 𝒪(i.elim 1 (fun _ ↦ 0)))).symm

/-- The two ranks (1, 0) characterize one positive summand and a trivial complement. -/
theorem nonempty_iso_one_biprod_free_iff (E : FiniteLocallyFreeSheaf.FixedRank P (n + 1)) :
    Nonempty (E.obj.obj ≅ 𝒪(1) ⊞ (Fr n).obj.obj) ↔
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 0) = 1 ∧
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 1) = 0 := by
  constructor
  · rintro ⟨e⟩
    simp [finrank_cohomology_tensor_of_split (fun i : Option (Fin n) ↦ i.elim 1 (fun _ ↦ 0))
      (e ≪≫ positiveModel k n), Fintype.sum_option, twistingSheafCohomologyRankFormula_zero,
      twistingSheafCohomologyRankFormula_one]
  · rintro ⟨h₀, h₁⟩
    obtain ⟨d, ha, ⟨e⟩⟩ := exists_iso_biproduct_twistingSheaf E
    obtain ⟨j, hj, hz⟩ := exists_degree_one_of_split d e h₀ h₁
    have hj0 : j = 0 := by
      by_contra h
      have := ha (Fin.zero_le j)
      rw [hj, hz _ (Ne.symm h)] at this
      omega
    subst j
    refine ⟨e ≪≫ ?_ ≪≫ (positiveModel k n).symm⟩
    apply biproduct.whiskerEquiv (finSuccEquiv n)
    intro i
    apply eqToIso
    apply congrArg (fun m ↦ 𝒪(m))
    cases i using Fin.cases with
    | zero => simpa using hj.symm
    | succ i => simpa using (hz _ (Fin.succ_ne_zero i)).symm

/-- For any two-term model of the twist by minus one, its differential
is bijective exactly on trivial bundles. The model may use infinite-dimensional
terms, as for the two affine charts. -/
theorem nonempty_iso_free_iff_bijective (E : FiniteLocallyFreeSheaf.FixedRank P n)
    {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (δ : V →ₗ[k] W)
    (e₀ : Cohomology (E.obj.obj ⊗ 𝒪(-1)) 0 ≃ LinearMap.ker δ)
    (e₁ : Cohomology (E.obj.obj ⊗ 𝒪(-1)) 1 ≃ W ⧸ LinearMap.range δ) :
    Nonempty (E.obj.obj ≅ (Fr n).obj.obj) ↔ Function.Bijective δ := by
  rw [nonempty_iso_free_iff, finrank_zero_iff, finrank_zero_iff,
    e₀.subsingleton_congr, e₁.subsingleton_congr,
    Submodule.subsingleton_iff_eq_bot, Submodule.Quotient.subsingleton_iff,
    LinearMap.ker_eq_bot, LinearMap.range_eq_top]
  rfl

/-- For any finite indexing of a splitting, the intrinsic degree is the sum
of the splitting degrees. Neither the order nor a rank comparison is required. -/
theorem vectorBundleDegree_eq_sum_of_split {J : Type*} [Fintype J]
    (E : FiniteLocallyFreeSheaf.FixedRank P n) (d : J → ℤ)
    (e : E.obj.obj ≅ ⨁ fun j ↦ 𝒪(d j)) :
    vectorBundleDegree k E = ∑ j, d j := by
  have h := finrank_cohomology_tensor_sub E (-1)
  simp only [neg_add_cancel, mul_zero, add_zero,
    finrank_cohomology_tensor_of_split d e, twistingSheafCohomologyRankFormula_zero,
    twistingSheafCohomologyRankFormula_one, Nat.cast_sum] at h
  rw [← h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by omega

/-- At degree zero, absence of sections after twisting down by one suffices. -/
theorem nonempty_iso_free_iff_of_degree_zero (E : FiniteLocallyFreeSheaf.FixedRank P n)
    (h : vectorBundleDegree k E = 0) :
    Nonempty (E.obj.obj ≅ (Fr n).obj.obj) ↔
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 0) = 0 := by
  have he := finrank_cohomology_tensor_sub E (-1)
  rw [h, neg_add_cancel, mul_zero, add_zero] at he
  rw [nonempty_iso_free_iff]
  omega

/-- At degree one, vanishing of the first cohomology after twisting down
by one characterizes the splitting with a single positive summand. -/
theorem nonempty_iso_one_biprod_free_iff_of_degree_one
    (E : FiniteLocallyFreeSheaf.FixedRank P (n + 1)) (h : vectorBundleDegree k E = 1) :
    Nonempty (E.obj.obj ≅ 𝒪(1) ⊞ (Fr n).obj.obj) ↔
      finrank k (Cohomology (E.obj.obj ⊗ 𝒪(-1)) 1) = 0 := by
  have he := finrank_cohomology_tensor_sub E (-1)
  rw [h, neg_add_cancel, mul_zero, add_zero] at he
  rw [nonempty_iso_one_biprod_free_iff]
  omega

end TauCeti.AlgebraicGeometry.projectiveLine
