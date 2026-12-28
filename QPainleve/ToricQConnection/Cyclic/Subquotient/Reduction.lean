/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Reduction.Finite
public import QPainleve.ToricQConnection.Cyclic.Subquotient.Step
public import QPainleve.ToricQConnection.Cyclic.Rank
import TauCeti.RingTheory.PowerSeries.Ideal

/-! # Finite one-step reductions -/

public section

open scoped PowerSeries Pointwise
open Module Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

universe w

variable {K : Type*} {M : Type w} [CommRing K] [AddCommGroup M] [Module K M] [Module K⟦X⟧ M]
    [IsScalarTower K K⟦X⟧ M]
    {m : ℕ} {a u v : ℤ} {L : Submodule K⟦X⟧ M}

section

variable {G : Type*} [Group G] [DistribMulAction G M] [SMulCommClass G K M]
    {z F p : G}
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
  let E := (PowerSeries.quotientSpanXAlgEquiv K K).toLinearEquiv
  have : Module.Finite K (K⟦X⟧ ⧸ I) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  have h := finite_restrictScalars_subquotient_smul (K := K) L I
  unfold I at h
  rw [ideal_span_singleton_smul, ← hx] at h
  exact c.finite_step cpz cpF e hp hm

end

section

variable {S : Type*} [Ring S] [SMul K S] [Module S M] [IsScalarTower K S M]
    {z F p : M ≃ₗ[K] M} (c : HasCyclicStep z F m a u v (L.restrictScalars K))
    (cpz : Commute p z) (cpF : Commute p F) (e : F * z = p * z * F)
    (hp : p • L.restrictScalars K = L.restrictScalars K)
    (hx : z • L.restrictScalars K = ((PowerSeries.X : K⟦X⟧) • L).restrictScalars K)
    (V : Submodule S M) (hz : z • V.restrictScalars K = V.restrictScalars K)
    (hF : F • V.restrictScalars K = V.restrictScalars K)

include c cpz cpF e hp hx hz hF in
/-- Additivity of one-step multiplicities, even when the lattice is not
free and the generic operators have no invariant complement. -/
theorem multiplicity_add [StrongRankCondition K] [HasRankNullity.{w} K]
    [Module.Finite K⟦X⟧ L] (hm : 0 < m) :
    let P := L.restrictScalars K
    let U := P ⊓ V.restrictScalars K
    let W := P.map (V.mkQ.restrictScalars K)
    let T := z ^ u * F ^ v
    let T' := V.quotientAut z hz ^ u * V.quotientAut F hF ^ v
    finrank K (P.Subquotient (T • P)) =
      finrank K (U.Subquotient (T • U)) + finrank K (W.Subquotient (T' • W)) := by
  have := c.finite_step_of_finite cpz cpF e hp hx hm
  have h := mkQ_parameter V hz hF u v 1
  simp only [zpow_one] at h
  have H := finrank_subquotient_smul_eq_add (f := V.mkQ.restrictScalars K)
    (T' := V.quotientAut z hz ^ u * V.quotientAut F hF ^ v) c.step h
    (fun _ hy ↦ MulAction.injective _ (hy.trans (smul_zero _).symm))
  rwa [LinearMap.ker_restrictScalars, ker_mkQ] at H

end

end QPainleve.ToricQConnection.HasCyclicStep
