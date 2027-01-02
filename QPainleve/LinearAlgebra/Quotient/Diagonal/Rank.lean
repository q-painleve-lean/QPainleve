/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import QPainleve.RingTheory.Spectrum.Prime.Rank
import QPainleve.LinearAlgebra.Quotient.Pi.Basic
import TauCeti.Algebra.Module.LinearMap.Index
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # A surjective diagonal with finite projective kernel -/

public section

namespace Submodule

open Module

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → Submodule R M} {r : ℕ}

/-- The diagonal is surjective and its kernel is a vector bundle of
the specified rank over the coefficient ring. -/
@[mk_iff] structure HasDiagonalRank (P : ι → Submodule R M) (r : ℕ) : Prop where
  surjective : Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ)
  finite : Module.Finite R ↥(⨅ i, P i)
  projective : Projective R ↥(⨅ i, P i)
  rank : ∀ p : PrimeSpectrum R, rankAtStalk ↥(⨅ i, P i) p = r

/-- For a free intersection the rank test reduces to its dimension,
finite generation and surjectivity of the diagonal. -/
theorem hasDiagonalRank_iff_finrank [Nontrivial R] (P : ι → Submodule R M)
    [Module.Free R ↥(⨅ i, P i)] (r : ℕ) :
    HasDiagonalRank P r ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) ∧
      Module.Finite R ↥(⨅ i, P i) ∧ Module.finrank R ↥(⨅ i, P i) = r := by
  rw [hasDiagonalRank_iff, Module.finite_projective_rankAtStalk_iff_finrank]

namespace HasDiagonalRank

variable (h : HasDiagonalRank P r)

include h

/-- A change of ambient coordinates preserves the rank of the diagonal. -/
theorem comap_equiv {N : Type*} [AddCommGroup N] [Module R N] (e : N ≃ₗ[R] M) :
    HasDiagonalRank (fun i ↦ (P i).comap e.toLinearMap) r := by
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e.toLinearMap
    (fun _ ↦ by rw [LinearMap.range_eq_top.mpr e.surjective, top_sup_eq])
  have hs := h.surjective.comp e.surjective
  change Function.Surjective ((LinearMap.pi fun i ↦ (P i).mkQ) ∘ₗ e.toLinearMap) at hs
  rw [hb] at hs
  let E := (e.ofSubmodule' (⨅ i, P i)).symm
  have := h.finite
  have := h.projective
  rw [hasDiagonalRank_iff, ← comap_iInf]
  exact ⟨(EquivLike.comp_surjective _ b).mp hs, Module.Finite.equiv E, Projective.of_equiv E,
    fun x ↦ (congrFun (rankAtStalk_eq_of_equiv E) x).symm.trans (h.rank x)⟩

/-- At one prime the kernel determines the numerical rank uniquely. -/
theorem unique [Nontrivial R] {s : ℕ} (g : HasDiagonalRank P s) : r = s :=
  let p := Classical.arbitrary (PrimeSpectrum R)
  (h.rank p).symm.trans (g.rank p)

/-- The diagonal rank survives extension of scalars if the original
intersection stays embedded after tensoring. -/
theorem baseChange_of_injective [Finite ι] (S : Type*) [CommRing S] [Algebra R S]
    (hi : Function.Injective ((⨅ i, P i).subtype.lTensor S)) :
    HasDiagonalRank (fun i ↦ (P i).baseChange S) r := by
  let e := iInfEquivOfEq S (baseChange_iInf_of_surjective_pi_mkQ S P h.surjective) hi
  have := h.finite
  have := h.projective
  refine ⟨surjective_pi_mkQ_baseChange S P h.surjective, Module.Finite.equiv e,
    Projective.of_equiv e, fun p ↦ ?_⟩
  rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, h.rank]

/-- Flatness of the product of principal parts suffices for arbitrary
base change. -/
theorem baseChange [Finite ι] (S : Type*) [CommRing S] [Algebra R S]
    [Module.Flat R (∀ i, M ⧸ P i)] :
    HasDiagonalRank (fun i ↦ (P i).baseChange S) r :=
  h.baseChange_of_injective S ((isPure_iInf_of_surjective_pi_mkQ h.surjective).lTensor_injective S)

end HasDiagonalRank

end Submodule

open LinearMap

namespace Submodule.HasDiagonalRank

variable {ι R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    {A B : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)]
    {f : ∀ i, A i →ₗ[R] M} {g : ∀ i, B i →ₗ[R] N} {r : ℕ}

/-- Transport a diagonal rank test along an isomorphism of ambient modules
and surjections between the sources. -/
theorem of_comp_eq_comp (h : HasDiagonalRank (fun i ↦ LinearMap.range (f i)) r)
    (e : N ≃ₗ[R] M) (a : ∀ i, B i →ₗ[R] A i) (ha : ∀ i, Function.Surjective (a i))
    (he : ∀ i, e.toLinearMap ∘ₗ g i = f i ∘ₗ a i) :
    HasDiagonalRank (fun i ↦ LinearMap.range (g i)) r := by
  have heq (i : ι) : LinearMap.range (g i) = (LinearMap.range (f i)).comap e.toLinearMap :=
    (comap_range_eq_range_of_regularity (fun x ↦ LinearMap.congr_fun (he i).symm x)
      e.injective (fun x _ _ ↦ ha i x)).symm
  simp_rw [heq]
  exact h.comap_equiv e

/-- The same square suffices for the recomputed ranges over any algebra. -/
theorem of_comp_eq_comp_baseChange (S : Type*) [CommRing S] [Algebra R S]
    (h : HasDiagonalRank (fun i ↦ LinearMap.range ((f i).baseChange S)) r)
    (e : N ≃ₗ[R] M) (a : ∀ i, B i →ₗ[R] A i) (ha : ∀ i, Function.Surjective (a i))
    (he : ∀ i, e.toLinearMap ∘ₗ g i = f i ∘ₗ a i) :
    HasDiagonalRank (fun i ↦ LinearMap.range ((g i).baseChange S)) r := by
  refine h.of_comp_eq_comp (e.baseChange R S N M) (fun i ↦ (a i).baseChange S)
    (fun i ↦ LinearMap.baseChange_surjective S (ha i)) fun i ↦ ?_
  exact (baseChange_comp _ _).symm.trans
    ((congrArg (LinearMap.baseChange S) (he i)).trans (baseChange_comp _ _))

end Submodule.HasDiagonalRank
