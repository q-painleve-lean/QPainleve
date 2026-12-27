/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.LocalProperties.Fiber
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension
import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The acyclic locus of a two-term complex

The locus of fibres where a differential is bijective commutes with arbitrary
base change. For finite projective terms it is open and represents the condition
that the pulled-back complex is acyclic.
-/

public section

open scoped TensorProduct
open Function Module

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N)

/-- The points where the fibre complex has zero cohomology in both degrees. -/
def acyclicLocus : Set (PrimeSpectrum R) :=
  {p | Bijective (f.baseChange p.asIdeal.ResidueField)}

theorem mem_acyclicLocus (p : PrimeSpectrum R) :
    p ∈ f.acyclicLocus ↔ Bijective (f.baseChange p.asIdeal.ResidueField) := by rfl

variable [Module.Finite R M] [Module.Finite R N]

/-- Over any field, test acyclicity using just the dimensions of the two terms
and of the cokernel before base change. -/
theorem bijective_baseChange_field_iff (K : Type*) [Field K] [Algebra R K] :
    Bijective (f.baseChange K) ↔ finrank K (K ⊗[R] M) = finrank K (K ⊗[R] N) ∧
      finrank K (K ⊗[R] (N ⧸ range f)) = 0 := by
  rw [(f.cokernelBaseChangeEquiv (S := K)).finrank_eq, finrank_zero_iff,
    Submodule.Quotient.subsingleton_iff, range_eq_top]
  exact ⟨fun h ↦ ⟨(LinearEquiv.ofBijective _ h).finrank_eq, h.2⟩,
    fun ⟨he, hs⟩ ↦ ⟨(injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩⟩

/-- The test at a point can be performed over any extension of its residue field. -/
theorem mem_acyclicLocus_iff_of_field (p : PrimeSpectrum R) (K : Type*) [Field K] [Algebra R K]
    (hp : (algebraMap R K).ker = p.asIdeal) :
    p ∈ f.acyclicLocus ↔ Bijective (f.baseChange K) := by
  rw [mem_acyclicLocus, bijective_baseChange_field_iff, bijective_baseChange_field_iff,
    p.asIdeal.finrank_tensorProduct_eq_finrank_fiber M K hp,
    p.asIdeal.finrank_tensorProduct_eq_finrank_fiber N K hp,
    p.asIdeal.finrank_tensorProduct_eq_finrank_fiber (N ⧸ range f) K hp]

/-- The acyclic locus pulls back along any ring map, without flatness or
projectivity hypotheses. -/
theorem acyclicLocus_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (f.baseChange S).acyclicLocus =
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' f.acyclicLocus := by
  ext p
  let k := p.asIdeal.ResidueField
  let e := (f.cokernelBaseChangeEquiv (S := S)).baseChange S k
  rw [Set.mem_preimage, mem_acyclicLocus, mem_acyclicLocus, bijective_baseChange_field_iff,
    bijective_baseChange_field_iff, ← e.finrank_eq]
  exact (congrArg₂ And
    (congrArg₂ Eq (p.asIdeal.finrank_fiber_baseChange (R := R) (M := M))
      (p.asIdeal.finrank_fiber_baseChange (R := R) (M := N)))
    (congrArg (· = 0) (p.asIdeal.finrank_fiber_baseChange (R := R) (M := N ⧸ range f)))).to_iff

/-- For finite flat terms the obstruction consists of the rank mismatch and
the support of the cokernel. No finiteness of the kernel is needed. -/
theorem acyclicLocus_eq [Flat R M] [Flat R N] :
    f.acyclicLocus = {p | rankAtStalk M p = rankAtStalk N p} ∩
      (Module.support R (N ⧸ range f))ᶜ := by
  ext p
  rw [mem_acyclicLocus, bijective_baseChange_field_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_compl_iff, mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton, rankAtStalk_eq, rankAtStalk_eq, finrank_zero_iff]

/-- The acyclic locus is open even if the source is merely finite. -/
theorem isOpen_acyclicLocus [Projective R N] : IsOpen f.acyclicLocus := by
  have := Module.finitePresentation_of_projective R N
  refine isOpen_iff_mem_nhds.mpr fun p hp ↦ ?_
  rw [mem_acyclicLocus, bijective_baseChange_field_iff] at hp
  change ∀ᶠ q in nhds p, q ∈ f.acyclicLocus
  filter_upwards [(isLocallyConstant_rankAtStalk (R := R) (M := N)).eventually_eq p,
    upperSemicontinuous_finrank_fiber M p _ (Nat.lt_succ_self _),
    upperSemicontinuous_finrank_fiber (N ⧸ range f) p 1 (by exact hp.2.trans_lt zero_lt_one)]
    with q hn hm hc
  rw [mem_acyclicLocus, bijective_baseChange_field_iff]
  rw [rankAtStalk_eq, rankAtStalk_eq] at hn
  have hz : finrank q.asIdeal.ResidueField (q.asIdeal.Fiber (N ⧸ range f)) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc)
  refine ⟨le_antisymm ((Nat.le_of_lt_succ hm).trans_eq (hp.1.trans hn.symm)) ?_, hz⟩
  apply finrank_le_finrank_of_surjective (f := f.baseChange q.asIdeal.ResidueField)
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← finrank_zero_iff (R := q.asIdeal.ResidueField),
    ← (f.cokernelBaseChangeEquiv (S := q.asIdeal.ResidueField)).finrank_eq]
  exact hz

/-- Acyclicity after scalar extension is equivalent to the entire image of
the test spectrum lying in the acyclic locus. -/
theorem bijective_baseChange_iff_range_subset_acyclicLocus [Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    Bijective (f.baseChange S) ↔
      Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ f.acyclicLocus := by
  rw [← Set.preimage_eq_univ_iff, ← acyclicLocus_baseChange, Set.eq_univ_iff_forall,
    bijective_iff_forall_bijective_lTensor_residueField]
  rfl

omit [Module.Finite R M] in
/-- For maps between fibrewise lines with a common source, their acyclic
loci cover exactly when the fibre kernels have zero intersection everywhere.
The targets and the number of maps are arbitrary. -/
theorem iUnion_acyclicLocus_eq_univ_iff {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] (g : ∀ i, M →ₗ[R] P i)
    (hM : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) = 1)
    (hP : ∀ i (p : PrimeSpectrum R),
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (P i)) = 1) :
    (⋃ i, (g i).acyclicLocus) = Set.univ ↔ ∀ p : PrimeSpectrum R,
      (⨅ i, ker ((g i).baseChange p.asIdeal.ResidueField)) = ⊥ := by
  rw [Set.eq_univ_iff_forall]
  refine forall_congr' fun p ↦ ?_
  let k := p.asIdeal.ResidueField
  have : IsSimpleModule k (k ⊗[R] M) := isSimpleModule_iff_finrank_eq_one.mpr (hM p)
  have := (isSimpleModule_iff k (k ⊗[R] M)).mp this
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact bot_unique (iInf_le_of_le i (ker_eq_bot.mpr ((g i).mem_acyclicLocus p |>.mp hi).1).le)
  · intro h
    obtain ⟨i, hi⟩ := not_forall.mp (mt iInf_eq_top.mpr (h.trans_ne bot_ne_top))
    have hi' := ker_eq_bot.mp ((eq_bot_or_eq_top _).resolve_right hi)
    have hfin : Module.Finite k (k ⊗[R] M) := Module.finite_of_finrank_pos (by rw [hM p]; decide)
    have hp : Module.Finite k (k ⊗[R] P i) := Module.finite_of_finrank_pos (by rw [hP i p]; decide)
    exact ⟨i, ((g i).mem_acyclicLocus p).mpr ⟨hi',
      (injective_iff_surjective_of_finrank_eq_finrank ((hM p).trans (hP i p).symm)).mp hi'⟩⟩

end LinearMap
