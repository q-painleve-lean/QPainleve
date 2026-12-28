/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Subquotient.Step
public import QPainleve.ToricQConnection.Cyclic.Rank
public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Multiplicities on invariant generic subspaces and quotients -/

public section

open scoped Pointwise PowerSeries nonZeroDivisors
open Module Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {K D M : Type*} [Field K] [Field D] [AddCommGroup M]
    [Algebra K⟦X⟧ D] [IsFractionRing K⟦X⟧ D] [Algebra K D]
    [Module K M] [Module K⟦X⟧ M] [Module D M]
    [IsScalarTower K K⟦X⟧ M] [IsScalarTower K D M] [IsScalarTower K⟦X⟧ D M]
    {z F p : M ≃ₗ[K] M} {m : ℕ} {a u v : ℤ} {L : Submodule K⟦X⟧ M}
    (c : HasCyclicStep z F m a u v (L.restrictScalars K))
    (cpz : Commute p z) (cpF : Commute p F) (e : F * z = p * z * F)
    (hp : p • L.restrictScalars K = L.restrictScalars K)
    (hx : ∀ x, z x = (PowerSeries.X : K⟦X⟧) • x)
    (V : Submodule D M) (hF : F • V.restrictScalars K = V.restrictScalars K)

omit [IsScalarTower K K⟦X⟧ M] in
include hx in
/-- The variable preserves every generic subspace in both directions. -/
theorem variable_stable : z • V.restrictScalars K = V.restrictScalars K := by
  let x := algebraMap K⟦X⟧ D PowerSeries.X
  have hx' : IsUnit x := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective K⟦X⟧ D)).mpr PowerSeries.X_ne_zero)
  calc
    _ = (x • V).restrictScalars K := by
      exact smul_restrictScalars_of_forall z x
        (fun t ↦ (hx t).trans (IsScalarTower.algebraMap_smul D PowerSeries.X t).symm) V
    _ = _ := by rw [smul_eq_self_of_isUnit hx']

omit [IsScalarTower K K⟦X⟧ M] in
include e hx hF in
/-- The commutator fixes every invariant subspace. -/
theorem commutator_stable : p • V.restrictScalars K = V.restrictScalars K := by
  have h := congrArg (fun g : M ≃ₗ[K] M ↦ g • V.restrictScalars K) e
  simpa only [mul_smul, variable_stable hx V, hF] using h.symm

include c cpz cpF e hp hx hF

/-- The multiplicity of the intersection lattice computes the generic
dimension of the invariant subspace. -/
theorem finrank_invariant [L.IsFullLattice D] :
    let U := L.restrictScalars K ⊓ V.restrictScalars K
    finrank D V = m * finrank K (U.Subquotient ((z ^ u * F ^ v) • U)) := by
  let U := L ⊓ V.restrictScalars K⟦X⟧
  have hU : U.restrictScalars K = L.restrictScalars K ⊓ V.restrictScalars K := by
    simp only [U, restrictScalars_inf, restrictScalars_restrictScalars]
  have : U.IsLattice D := IsLattice.inf_left D L (V.restrictScalars K⟦X⟧)
  have hc : HasCyclicStep z F m a u v (U.restrictScalars K) := by
    rw [hU]
    exact c.inf_restrictScalars V (variable_stable hx V) hF
  have hpp : p • U.restrictScalars K = U.restrictScalars K := by
    have hs := commutator_stable e hx V hF
    rw [hU]
    have hm := Submodule.map_inf (p := L.restrictScalars K) (q := V.restrictScalars K)
      (DistribSMul.toLinearMap K M p) p.injective
    exact hm.trans (congrArg₂ (· ⊓ ·) hp hs)
  have hr := hc.finrank_span D cpz cpF e hpp
    (smul_restrictScalars_of_forall z (PowerSeries.X : K⟦X⟧) hx U)
  have hs : span D (U : Set M) = V := by
    unfold U
    rw [span_inf_restrictScalars_of_isLocalization L K⟦X⟧⁰ V,
      IsFullLattice.span_eq_top, top_inf_eq]
  rwa [hs, hU] at hr

/-- The quotient lattice has the same denominator. Its one-step quotient
computes the multiplicity in the generic quotient. -/
theorem finrank_quotient [L.IsFullLattice D] :
    let U := (L.restrictScalars K).map (V.mkQ.restrictScalars K)
    let T := V.quotientAut K ⟨z, (variable_stable hx V)⟩ ^ u * V.quotientAut K ⟨F, hF⟩ ^ v
    finrank D (M ⧸ V) = m * finrank K (U.Subquotient (T • U)) := by
  let U := L.map (V.mkQ.restrictScalars K⟦X⟧)
  have hz := variable_stable hx V
  have hs := commutator_stable e hx V hF
  have hU : U.restrictScalars K = (L.restrictScalars K).map (V.mkQ.restrictScalars K) := by
    unfold U
    rw [restrictScalars_map]
    rfl
  have hc : HasCyclicStep (V.quotientAut K ⟨z, hz⟩) (V.quotientAut K ⟨F, hF⟩) m a u v
      (U.restrictScalars K) := by
    rw [hU]
    exact c.map_mkQ V hz hF
  have hpp : V.quotientAut K ⟨p, hs⟩ • U.restrictScalars K = U.restrictScalars K := by
    rw [hU]
    refine (smul_map_restrictScalars_of_forall (V.mkQ.restrictScalars K)
      (V.quotientAut K ⟨p, hs⟩) p (fun x ↦ V.quotientAut_mk (R := K) ⟨p, hs⟩ x)
      (L.restrictScalars K)).trans ?_
    rw [hp, restrictScalars_restrictScalars]
  have hxx (x : M ⧸ V) : V.quotientAut K ⟨z, hz⟩ x = (PowerSeries.X : K⟦X⟧) • x := by
    obtain ⟨y, rfl⟩ := V.mkQ_surjective x
    rw [mkQ_apply, quotientAut_mk, hx]
    exact (V.mkQ.restrictScalars K⟦X⟧).map_smul _ _
  have he : V.quotientAut K ⟨F, hF⟩ * V.quotientAut K ⟨z, hz⟩ =
      V.quotientAut K ⟨p, hs⟩ * V.quotientAut K ⟨z, hz⟩ * V.quotientAut K ⟨F, hF⟩ := by
    rw [← map_mul, ← map_mul, ← map_mul]
    exact congrArg (V.quotientAut K) (Subtype.ext e)
  have hz' : Commute (⟨p, hs⟩ : MulAction.stabilizer (M ≃ₗ[K] M) (V.restrictScalars K))
      ⟨z, hz⟩ := Subtype.ext cpz.eq
  have hf' : Commute (⟨p, hs⟩ : MulAction.stabilizer (M ≃ₗ[K] M) (V.restrictScalars K))
      ⟨F, hF⟩ := Subtype.ext cpF.eq
  have hr := hc.finrank_span D (hz'.map (V.quotientAut K)) (hf'.map (V.quotientAut K)) he hpp
    (smul_restrictScalars_of_forall (V.quotientAut K ⟨z, hz⟩) (PowerSeries.X : K⟦X⟧) hxx U)
  rwa [IsFullLattice.span_eq_top, finrank_top, hU] at hr

end QPainleve.ToricQConnection.HasCyclicStep
