/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import QPainleve.LinearAlgebra.End.QuotientRangePow.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Rank of the cokernel of an injective power -/

public section

open LinearMap Module

variable {R M : Type*} [Ring R] [StrongRankCondition R] [AddCommGroup M] [Module R M]

/-- Each layer of the quotient by the image of a power contributes
one copy of the original cokernel, even in infinite rank. -/
theorem Module.End.rank_quotient_range_pow {U : End R M} (hu : Function.Injective U)
    [Module.Free R (M ⧸ range U)] (m : ℕ) :
    Module.rank R (M ⧸ range (U ^ m)) = m * Module.rank R (M ⧸ range U) := by
  let b := Free.chooseBasis R (M ⧸ range U)
  choose v hv using fun i ↦ (range U).mkQ_surjective (b i)
  obtain ⟨B, _⟩ := exists_basis_quotient_range_pow hu b v hv m
  rw [← B.mk_eq_rank'', ← b.mk_eq_rank'']
  simp

/-- The finite rank convention gives the same formula, with both sides
zero if the first cokernel is infinite-dimensional. -/
theorem Module.End.finrank_quotient_range_pow {U : End R M} (hu : Function.Injective U)
    [Module.Free R (M ⧸ range U)] (m : ℕ) :
    finrank R (M ⧸ range (U ^ m)) = m * finrank R (M ⧸ range U) := by
  simp [finrank, rank_quotient_range_pow hu]

/-- An endomorphism injective on the given stable submodule has the
same rank formula for the interval from the submodule to its image. -/
theorem Submodule.finrank_subquotient_map_pow {T : End R M} {P : Submodule R M}
    (ht : ∀ x ∈ P, T x ∈ P) (hi : Function.Injective (T.restrict ht))
    [Module.Free R (P.Subquotient (P.map T))] (m : ℕ) :
    finrank R (P.Subquotient (P.map (T ^ m))) = m * finrank R (P.Subquotient (P.map T)) := by
  have he : Module.Free R (P ⧸ range (T.restrict ht)) := by
    rw [range_restrict]
    infer_instance
  have e := Module.End.finrank_quotient_range_pow hi m
  rw [Module.End.pow_restrict, range_restrict, range_restrict] at e
  exact e

open scoped Pointwise

namespace Submodule

section

variable {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass G R M]
    {T : G} {P : Submodule R M}

/-- The quotient by a power of an automorphism preserving a submodule
has rank equal to the period times the one-step rank. -/
theorem finrank_subquotient_pow_smul (ht : T • P ≤ P)
    [Module.Free R (P.Subquotient (T • P))] (m : ℕ) :
    finrank R (P.Subquotient (T ^ m • P)) = m * finrank R (P.Subquotient (T • P)) := by
  let U := DistribMulAction.toModuleEnd R M (S := G)
  have he : ∀ x ∈ P, U T x ∈ P :=
    fun x hx ↦ ht (smul_mem_pointwise_smul x T P hx)
  have hi : Function.Injective ((U T).restrict he) := fun x y h ↦
    Subtype.ext (MulAction.injective T (congrArg Subtype.val h))
  change finrank R (P.Subquotient (P.map (U (T ^ m)))) = _
  rw [map_pow]
  have : Module.Free R (P.Subquotient (P.map (U T))) :=
    inferInstanceAs (Module.Free R (P.Subquotient (T • P)))
  exact finrank_subquotient_map_pow he hi m

end

variable {G : Type*} [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    {T : G} {P : Submodule R M}

omit [StrongRankCondition R] in
/-- If the quotient over a nonempty period is finite then so is its
first layer. No freeness or Noetherian hypothesis is needed. -/
theorem finite_subquotient_smul_of_pow (ht : T • P ≤ P) {m : ℕ} (hm : 0 < m)
    [Module.Finite R (P.Subquotient (T ^ m • P))] :
    Module.Finite R (P.Subquotient (T • P)) := by
  have hle : T ^ m • P ≤ T • P := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ', mul_smul]
    exact smul_mono_right T (pow_smul_le ht k)
  exact Module.Finite.of_surjective
    (Subquotient.map (p := P) (p' := P) LinearMap.id le_rfl hle)
    ((Subquotient.map_surjective_iff ..).mpr (by simp))

end Submodule
