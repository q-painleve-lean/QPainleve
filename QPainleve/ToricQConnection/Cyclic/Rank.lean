/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Reduction.Finite
public import QPainleve.LinearAlgebra.End.QuotientRangePow.Rank
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Reduction.Rank
public import Mathlib.Algebra.Module.Lattice.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Module.Lattice.ValuationRing
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Ranks of cyclic lattices and their induced steps

The parameter need only be linear over the coefficient ring. In
particular no linearity over the power series ring is used in passing
from a full period to one step. The rank calculation also applies to
lattices spanning proper subspaces of the punctured space.
-/

public section

open scoped Pointwise PowerSeries
open Module Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    {p z F : G} {m : ℕ} {a u v : ℤ}

section

variable {R : Type*} [Ring R] [Module R M] [SMulCommClass G R M] {P : Submodule R M}
    (c : HasCyclicStep z F m a u v P) (hz : Commute p z) (hf : Commute p F)
    (h : F * z = p * z * F) (hp : p • P = P)

include c hz hf h hp

/-- A finite reduction modulo the variable gives a finite one-step quotient. -/
theorem finite_step (hm : 0 < m) [Module.Finite R (P.Subquotient (z • P))] :
    Module.Finite R (P.Subquotient ((z ^ u * F ^ v) • P)) := by
  have : Module.Finite R (P.Subquotient ((z ^ u * F ^ v) ^ m • P)) := by
    rw [c.period hz hf h hp]
    infer_instance
  exact finite_subquotient_smul_of_pow c.step hm

/-- The dimension of a full period is the denominator times the dimension
of one step. In particular this applies over a division ring. -/
theorem finrank_period [StrongRankCondition R]
    [Module.Free R (P.Subquotient ((z ^ u * F ^ v) • P))] :
    finrank R (P.Subquotient (z • P)) =
      m * finrank R (P.Subquotient ((z ^ u * F ^ v) • P)) := by
  rw [← c.period hz hf h hp]
  exact finrank_subquotient_pow_smul c.step (MulAction.injective _).injOn m

end

section

variable {K : Type*} [CommRing K] [Module K M] [SMulCommClass G K M]
    [Module K⟦X⟧ M] [IsScalarTower K K⟦X⟧ M] {L : Submodule K⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (L.restrictScalars K))
    (cpz : Commute p z) (cpF : Commute p F) (e : F * z = p * z * F)
    (hp : p • L.restrictScalars K = L.restrictScalars K)
    (hx : z • L.restrictScalars K = ((PowerSeries.X : K⟦X⟧) • L).restrictScalars K)

include c cpz cpF e hp hx in
/-- One step is finite over the coefficients as soon as the lattice is finite
over the power series ring. The lattice need not be free. -/
theorem finite_step_of_finite [Module.Finite K⟦X⟧ L] (hm : 0 < m) :
    Module.Finite K
      ((L.restrictScalars K).Subquotient ((z ^ u * F ^ v) • L.restrictScalars K)) := by
  let I := Ideal.span {(PowerSeries.X : K⟦X⟧)}
  have h := finite_restrictScalars_subquotient_smul (K := K) L I
  unfold I at h
  rw [ideal_span_singleton_smul, ← hx] at h
  exact c.finite_step cpz cpF e hp hm

end

variable {K : Type*} [Field K] [Module K M] [SMulCommClass G K M]
    [Module K⟦X⟧ M] [IsScalarTower K K⟦X⟧ M]

/-- For a power series lattice, the dimension of its generic span
is a multiple of the period. The image by the variable agrees
with the image by multiplication by `X`. The parameter can act semilinearly. -/
theorem finrank_span (D : Type*) [Field D] [Algebra K⟦X⟧ D] [FaithfulSMul K⟦X⟧ D]
    [Module D M] [IsScalarTower K⟦X⟧ D M] {L : Submodule K⟦X⟧ M} [L.IsLattice D]
    (c : HasCyclicStep z F m a u v (L.restrictScalars K))
    (hz : Commute p z) (hf : Commute p F) (h : F * z = p * z * F)
    (hp : p • L.restrictScalars K = L.restrictScalars K)
    (hx : z • L.restrictScalars K = ((PowerSeries.X : K⟦X⟧) • L).restrictScalars K) :
    finrank D (span D (L : Set M)) =
      m * finrank K
        ((L.restrictScalars K).Subquotient ((z ^ u * F ^ v) • L.restrictScalars K)) := by
  have := IsLattice.free_of_valuationRing D L
  let e := (PowerSeries.quotientSpanXAlgEquiv K K).toLinearEquiv
  have := e.symm.injective.nontrivial
  have hr := finrank_restrictScalars_subquotient_smul (K := K) L
    (Ideal.span {(PowerSeries.X : K⟦X⟧)})
  rw [ideal_span_singleton_smul, ← hx, e.finrank_eq, finrank_self, one_mul] at hr
  rw [IsLattice.finrank_span_eq_finrank, ← hr, c.finrank_period hz hf h hp]

end QPainleve.ToricQConnection.HasCyclicStep
