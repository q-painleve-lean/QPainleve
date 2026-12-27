/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.LocalProperties.Fiber
public import TauCeti.RingTheory.Spectrum.Prime.IsomorphismLocus
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.Spectrum.Prime.Semicontinuity
public import QPainleve.LinearAlgebra.TensorProduct.Bijective
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.RingTheory.Spectrum.Prime.Point
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The acyclic locus of a two-term complex

The locus of fibres where a differential is bijective commutes with arbitrary
base change. For finite modules with projective target it agrees with
`LinearMap.isoLocus` by `LinearMap.acyclicLocus_eq_isoLocus`. It is then open
and represents the condition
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

theorem acyclicLocus_def :
    f.acyclicLocus = {p | Bijective (f.baseChange p.asIdeal.ResidueField)} := by rfl

@[simp]
theorem mem_acyclicLocus (p : PrimeSpectrum R) :
    p ∈ f.acyclicLocus ↔ Bijective (f.baseChange p.asIdeal.ResidueField) := by rfl

/-- The test at a point can be performed over any extension of its residue field. -/
theorem mem_acyclicLocus_iff_of_field (p : PrimeSpectrum R) (K : Type*) [Field K] [Algebra R K]
    (hp : (algebraMap R K).ker = p.asIdeal) :
    p ∈ f.acyclicLocus ↔ Bijective (f.baseChange K) := by
  obtain ⟨_, _⟩ := Ideal.exists_algebra_residueField_isScalarTower p.asIdeal hp
  rw [mem_acyclicLocus, ← f.bijective_baseChange_baseChange_iff p.asIdeal.ResidueField K,
    baseChange_bijective_iff (A := K) (f := f.baseChange p.asIdeal.ResidueField)]

/-- The acyclic locus pulls back along any ring map, without flatness or
projectivity hypotheses. -/
theorem acyclicLocus_baseChange (S : Type*) [CommRing S] [Algebra R S] :
    (f.baseChange S).acyclicLocus =
      PrimeSpectrum.comap (algebraMap R S) ⁻¹' f.acyclicLocus := by
  ext p
  rw [Set.mem_preimage, mem_acyclicLocus,
    f.bijective_baseChange_baseChange_iff S p.asIdeal.ResidueField]
  exact (f.mem_acyclicLocus_iff_of_field _ _ (by
    rw [IsScalarTower.algebraMap_eq R S p.asIdeal.ResidueField, ← RingHom.comap_ker,
      Ideal.ker_algebraMap_residueField]
    rfl)).symm

/-- Isomorphic two-term complexes have identical acyclic loci, without
finiteness or projectivity assumptions on the modules. -/
theorem acyclicLocus_congr {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N')
    (f' : M' →ₗ[R] N') (h : eN.toLinearMap ∘ₗ f = f' ∘ₗ eM.toLinearMap) :
    f.acyclicLocus = f'.acyclicLocus := by
  ext p
  let k := p.asIdeal.ResidueField
  have he := congrArg (baseChange k) h
  rw [baseChange_comp, baseChange_comp] at he
  rw [mem_acyclicLocus, mem_acyclicLocus]
  exact (LinearEquiv.bijective_iff_of_comp_eq (eM.baseChange R k _ _)
    (eN.baseChange R k _ _) he).symm

variable [Module.Finite R M] [Module.Finite R N]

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
  rw [mem_acyclicLocus]
  rw [rankAtStalk_eq, rankAtStalk_eq] at hn
  have hz : finrank q.asIdeal.ResidueField (q.asIdeal.Fiber (N ⧸ range f)) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc)
  have hs := (f.finrank_baseChange_coker_eq_zero_iff q.asIdeal.ResidueField).mp hz
  exact OrzechProperty.bijective_of_surjective_of_finrank_le _ hs
    ((Nat.le_of_lt_succ hm).trans_eq (hp.1.trans hn.symm))

/-- Global acyclicity of a map of finite modules with projective target
is detected by its fibres over all primes. -/
theorem acyclicLocus_eq_univ_iff [Projective R N] : f.acyclicLocus = Set.univ ↔ Bijective f := by
  rw [Set.eq_univ_iff_forall, bijective_iff_forall_bijective_lTensor_residueField]
  rfl

/-- Acyclicity after scalar extension is equivalent to the entire image of
the test spectrum lying in the acyclic locus. -/
theorem bijective_baseChange_iff_range_subset_acyclicLocus [Projective R N]
    (S : Type*) [CommRing S] [Algebra R S] :
    Bijective (f.baseChange S) ↔
      Set.range (PrimeSpectrum.comap (algebraMap R S)) ⊆ f.acyclicLocus := by
  rw [← Set.preimage_eq_univ_iff, ← acyclicLocus_baseChange, acyclicLocus_eq_univ_iff]

/-- For finite modules with projective target, testing on residue fields
detects exactly where the map on stalks is an isomorphism. -/
theorem acyclicLocus_eq_isoLocus [Projective R N] : f.acyclicLocus = f.isoLocus := by
  ext p
  rw [mem_isoLocus, ← IsLocalization.baseChange_bijective_iff p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal), bijective_baseChange_iff_range_subset_acyclicLocus,
    PrimeSpectrum.localization_comap_range _ p.asIdeal.primeCompl]
  constructor
  · intro hp q hq
    apply f.isOpen_acyclicLocus.stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes q p).mp ?_) hp
    exact fun x hx ↦ by_contra fun h ↦ Set.disjoint_left.mp hq h hx
  · exact fun h ↦ h (Set.disjoint_left.mpr fun _ hx hy ↦ hx hy)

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
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact bot_unique (iInf_le_of_le i (ker_eq_bot.mpr ((g i).mem_acyclicLocus p |>.mp hi).1).le)
  · intro h
    obtain ⟨i, hi⟩ := not_forall.mp (mt iInf_eq_top.mpr (h.trans_ne bot_ne_top))
    have : IsSimpleModule k (k ⊗[R] P i) := isSimpleModule_iff_finrank_eq_one.mpr (hP i p)
    exact ⟨i, ((g i).mem_acyclicLocus p).mpr
      (LinearMap.bijective_of_ne_zero (ker_eq_top.not.mp hi))⟩

end LinearMap
