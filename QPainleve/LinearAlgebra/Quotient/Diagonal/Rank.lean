/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Intersection
public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
public import QPainleve.RingTheory.Spectrum.Prime.Rank
import QPainleve.LinearAlgebra.Quotient.Pi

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
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P e
  have hs := h.surjective.comp e.surjective
  change Function.Surjective ((LinearMap.pi fun i ↦ (P i).mkQ) ∘ₗ e.toLinearMap) at hs
  rw [hb] at hs
  have ht : (⨅ i, (P i).comap e.toLinearMap).map e.toLinearMap = ⨅ i, P i := by
    rw [← comap_iInf, map_comap_eq_of_surjective e.surjective]
  let E := (e.ofSubmodules _ _ ht).symm
  have := h.finite
  have := h.projective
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
