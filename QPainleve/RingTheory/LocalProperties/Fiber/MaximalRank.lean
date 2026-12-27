/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Basic
public import TauCeti.RingTheory.LocalProperties.Fiber.KernelBaseChange
import TauCeti.LinearAlgebra.Determinant.Line
import TauCeti.RingTheory.Flat.Reduced.ConstantRank
import TauCeti.RingTheory.LocalProperties.Fiber.Surjectivity

/-!
# Two-term complexes of maximal rank on closed fibres

The differential may be injective at some closed points and surjective at others.
Both cohomology modules are finite projective, with ranks given by the positive
and negative parts of the Euler characteristic, even after nonflat base change.
-/

public section

open scoped TensorProduct
open Module Function

namespace LinearMap

/-- At a single prime the expected cokernel rank forces maximal rank of the
fiber map. No condition on the other fibers is required. -/
theorem maximalRank_fiber_of_rankAtStalk_cokernel
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} [Module.Finite R M] [Module.Finite R N]
    [Module.Flat R M] [Module.Flat R N] [Module.Flat R (N ⧸ range f)] (p : PrimeSpectrum R)
    (hc : rankAtStalk (N ⧸ range f) p = rankAtStalk N p - rankAtStalk M p) :
    Injective (f.baseChange p.asIdeal.ResidueField) ∨
      Surjective (f.baseChange p.asIdeal.ResidueField) := by
  by_cases hs : rankAtStalk (N ⧸ range f) p = 0
  · exact Or.inr ((f.notMem_support_cokernel_iff_surjective_baseChange p).mp
      ((rankAtStalk_eq_zero_iff_notMem_support p).mp hs))
  · left
    rw [← ker_eq_bot, ← Submodule.finrank_eq_zero]
    have he := f.finrank_fiber_quotient_range_add_finrank_fiber p
    simp only [rankAtStalk_eq] at hc hs
    omega

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- The differential has maximal rank at each closed point. Its direction may vary. -/
def HasMaximalRankOnClosedFibers : Prop :=
  ∀ (m : Ideal R) [m.IsMaximal], Injective (f.baseChange m.ResidueField) ∨
    Surjective (f.baseChange m.ResidueField)

/-- The closed-fiber condition can be checked directly on the residue-field maps. -/
theorem hasMaximalRankOnClosedFibers_iff :
    f.HasMaximalRankOnClosedFibers ↔ ∀ (m : Ideal R) [m.IsMaximal],
      Injective (f.baseChange m.ResidueField) ∨ Surjective (f.baseChange m.ResidueField) :=
  Iff.rfl

variable {f} [Module.Finite R N]

namespace HasMaximalRankOnClosedFibers

variable [Module.Finite R M] (h : f.HasMaximalRankOnClosedFibers)
include h

/-- The maximal-rank condition supplies the kernel comparison criterion at each closed
point. This feeds the projectivity and arbitrary tensor comparison theorems. -/
theorem surjective_tensorKer_residueField [Module.Flat R N] (m : Ideal R) [hm : m.IsMaximal] :
    Surjective (f.tensorKer m.ResidueField m.ResidueField) := by
  rcases h m with hi | hs
  · have : Subsingleton (ker (f.baseChange m.ResidueField)) :=
      Submodule.subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr hi)
    exact Function.surjective_to_subsingleton (show _ → ker (f.baseChange m.ResidueField) from
      f.tensorKer m.ResidueField m.ResidueField)
  · let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
    rw [surjective_tensorKer_residueField_iff_mem_freeLocus f p, mem_freeLocus]
    have := notMem_support_iff.mp
      ((f.notMem_support_cokernel_iff_surjective_baseChange p).mpr hs)
    infer_instance

variable [Projective R N]

/-- The cokernel is projective, even if the source need not be projective. -/
theorem projective_cokernel : Module.Projective R (N ⧸ range f) :=
  f.projective_quotient_range_of_forall_surjective_tensorKer_residueField
    h.surjective_tensorKer_residueField

/-- The kernel comparison is an equivalence after tensoring with any module.
Taking P = S gives the scalar extension comparison. -/
noncomputable def kerBaseChangeEquiv (S P : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P] :
    P ⊗[R] ker f ≃ₗ[S] ker (TensorProduct.AlgebraTensorModule.lTensor S P f) :=
  LinearEquiv.ofBijective _ (f.bijective_tensorKer_of_forall_surjective_tensorKer_residueField
    h.surjective_tensorKer_residueField S P)

/-- The comparison is the canonical map from the tensor product of the kernel. -/
@[simp] theorem kerBaseChangeEquiv_apply (S P : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (x : P ⊗[R] ker f) : h.kerBaseChangeEquiv S P x = f.tensorKer S P x := (rfl)

/-- Finiteness of the kernel needs no Noetherian hypothesis. -/
theorem finite_ker : Module.Finite R (ker f) := by
  have := h.projective_cokernel
  obtain ⟨_, hq⟩ := f.isComplemented_ker_of_projective_quotient
  exact Module.Finite.of_isCompl hq

variable [Projective R M]

/-- The kernel is projective for a differential between projective terms. -/
theorem projective_ker : Module.Projective R (ker f) :=
  (f.projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField
    h.surjective_tensorKer_residueField).mp inferInstance

/-- At every prime the cohomology ranks are the two truncated differences
of the ranks of the terms. -/
theorem ranks (p : PrimeSpectrum R) :
    rankAtStalk (ker f) p = rankAtStalk M p - rankAtStalk N p ∧
    rankAtStalk (N ⧸ range f) p = rankAtStalk N p - rankAtStalk M p := by
  have := h.finite_ker
  have := h.projective_ker
  have := h.projective_cokernel
  obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
  rw [rankAtStalk_eq_of_le_of_finite_of_flat' _ hpm,
    rankAtStalk_eq_of_le_of_finite_of_flat' M hpm,
    rankAtStalk_eq_of_le_of_finite_of_flat' N hpm,
    rankAtStalk_eq_of_le_of_finite_of_flat' (N ⧸ range f) hpm]
  let q : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  have hc := f.finrank_fiber_quotient_range_add_finrank_fiber q
  have hk := f.finrank_fiber_ker_add_finrank_fiber q
  change rankAtStalk (ker f) q = rankAtStalk M q - rankAtStalk N q ∧
    rankAtStalk (N ⧸ range f) q = rankAtStalk N q - rankAtStalk M q
  rcases h m with hi | hs
  · have hz : finrank q.asIdeal.ResidueField (ker (f.baseChange q.asIdeal.ResidueField)) = 0 :=
      LinearMap.finrank_ker_eq_zero_of_injective hi
    simp only [rankAtStalk_eq]
    omega
  · have hz := (rankAtStalk_eq_zero_iff_notMem_support q).mpr
      ((f.notMem_support_cokernel_iff_surjective_baseChange q).mpr hs)
    simp only [rankAtStalk_eq] at hz ⊢
    omega

/-- For any base change the cohomology ranks are given by the Euler characteristic
at the image point. The base algebra need not be flat or reduced. -/
theorem ranks_baseChange {S : Type*} [CommRing S] [Algebra R S] (p : PrimeSpectrum S)
    {χ : ℤ} (hχ : (rankAtStalk M (p.comap (algebraMap R S)) : ℤ) -
      rankAtStalk N (p.comap (algebraMap R S)) = χ) :
    rankAtStalk (ker (f.baseChange S)) p = χ.toNat ∧
    rankAtStalk ((S ⊗[R] N) ⧸ range (f.baseChange S)) p = (-χ).toNat := by
  have := h.finite_ker
  have := h.projective_ker
  have := h.projective_cokernel
  rw [← rankAtStalk_eq_of_equiv (h.kerBaseChangeEquiv S S),
    ← rankAtStalk_eq_of_equiv (f.cokernelBaseChangeEquiv (S := S)),
    rankAtStalk_baseChange, rankAtStalk_baseChange]
  obtain ⟨hk, hc⟩ := h.ranks (p.comap (algebraMap R S))
  omega

/-- Maximal rank persists after arbitrary base change. -/
theorem baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (f.baseChange S).HasMaximalRankOnClosedFibers := by
  intro m hm
  let p : PrimeSpectrum S := ⟨m, hm.isPrime⟩
  have := h.projective_cokernel
  let e := f.cokernelBaseChangeEquiv (S := S)
  have := Module.Projective.of_equiv e
  apply maximalRank_fiber_of_rankAtStalk_cokernel (f := f.baseChange S) p
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, rankAtStalk_baseChange,
    rankAtStalk_baseChange]
  exact (h.ranks _).2

end HasMaximalRankOnClosedFibers

/-- For finite projective terms, testing maximal rank at closed points is
equivalent to testing every prime. -/
theorem hasMaximalRankOnClosedFibers_iff_forall_prime [Module.Finite R M]
    [Projective R M] [Projective R N] :
    f.HasMaximalRankOnClosedFibers ↔ ∀ (p : PrimeSpectrum R),
      Injective (f.baseChange p.asIdeal.ResidueField) ∨
        Surjective (f.baseChange p.asIdeal.ResidueField) := by
  constructor
  · intro h p
    have := h.projective_cokernel
    exact maximalRank_fiber_of_rankAtStalk_cokernel p (h.ranks p).2
  · exact fun h m hm ↦ h ⟨m, hm.isPrime⟩

end LinearMap
