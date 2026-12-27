/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.LocalProperties.Fiber.KernelBaseChange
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

/-- At a point where the differential is surjective, its cokernel vanishes locally. -/
theorem notMem_support_cokernel_of_surjective_baseChange (p : PrimeSpectrum R)
    (h : Surjective (f.baseChange p.asIdeal.ResidueField)) :
    p ∉ Module.support R (N ⧸ range f) := by
  rw [mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  have : Subsingleton ((p.asIdeal.ResidueField ⊗[R] N) ⧸
      range (f.baseChange p.asIdeal.ResidueField)) :=
    Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr h)
  exact (f.cokernelBaseChangeEquiv (S := p.asIdeal.ResidueField)).injective.subsingleton

namespace HasMaximalRankOnClosedFibers

variable [Module.Finite R M] [Projective R N] (h : f.HasMaximalRankOnClosedFibers)
include h

private theorem surj (m : Ideal R) [hm : m.IsMaximal] :
    Surjective (f.tensorKer m.ResidueField m.ResidueField) := by
  rcases h m with hi | hs
  · have : Subsingleton (ker (f.baseChange m.ResidueField)) := by
      rw [ker_eq_bot.mpr hi]
      infer_instance
    exact fun y ↦ ⟨0, @Subsingleton.elim _ this _ y⟩
  · let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
    rw [surjective_tensorKer_residueField_iff_mem_freeLocus f p, mem_freeLocus]
    have := notMem_support_iff.mp (notMem_support_cokernel_of_surjective_baseChange p hs)
    infer_instance

/-- Kernel formation commutes with tensoring by any module. -/
theorem bijective_tensorKer (S P : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P] :
    Bijective (f.tensorKer S P) :=
  f.bijective_tensorKer_of_forall_surjective_tensorKer_residueField h.surj S P

/-- The first cohomology module is projective. -/
theorem projective_cokernel : Projective R (N ⧸ range f) :=
  f.projective_quotient_range_of_forall_surjective_tensorKer_residueField h.surj

/-- Finiteness of the kernel needs no Noetherian hypothesis. -/
theorem finite_ker : Module.Finite R (ker f) := by
  have := h.projective_cokernel
  obtain ⟨_, hq⟩ := f.isComplemented_ker_of_projective_quotient
  exact Module.Finite.of_isCompl hq

/-- With projective source, the zeroth cohomology module is projective as well. -/
theorem projective_ker [Projective R M] : Projective R (ker f) :=
  (f.projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField h.surj).mp
    inferInstance

variable [Projective R M]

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
      Submodule.finrank_eq_zero.mpr (ker_eq_bot.mpr hi)
    simp only [rankAtStalk_eq]
    omega
  · have hz := (rankAtStalk_eq_zero_iff_notMem_support q).mpr
      (notMem_support_cokernel_of_surjective_baseChange q hs)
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
  let e : S ⊗[R] ker f ≃ₗ[S] ker (f.baseChange S) :=
    LinearEquiv.ofBijective _ (h.bijective_tensorKer S S)
  rw [← rankAtStalk_eq_of_equiv e,
    ← rankAtStalk_eq_of_equiv (f.cokernelBaseChangeEquiv (S := S)),
    rankAtStalk_baseChange, rankAtStalk_baseChange]
  obtain ⟨hk, hc⟩ := h.ranks (p.comap (algebraMap R S))
  omega

end HasMaximalRankOnClosedFibers
end LinearMap
