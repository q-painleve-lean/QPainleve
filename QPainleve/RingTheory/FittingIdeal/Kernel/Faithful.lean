/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.FittingIdeal.Determinant

/-! # Faithful solution modules and the zeroth Fitting ideal -/

public section

open Module TauCeti TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- The equations of the dual cokernel annihilate every solution, even
before imposing any bound on fibre dimensions. -/
theorem map_fittingIdeal_coker_dualMap_le_annihilator_ker :
    Ideal.map (algebraMap R S) (fittingIdeal R C 0) ≤ annihilator S (ker (d.baseChange S)) := by
  let q := d.dualMap.cokernelBaseChangeEquiv (S := S)
  rw [← fittingIdeal_baseChange, fittingIdeal_congr q]
  refine fittingIdeal_zero_le_annihilator.trans ?_
  intro r hr
  rw [Module.mem_annihilator] at hr ⊢
  intro x
  apply Subtype.ext
  apply Module.eval_apply_injective S
  ext φ
  obtain ⟨ψ, rfl⟩ := (Module.Dual.baseChangeEvaluationEquiv (R := R)
    (M := M) (A := S)).surjective φ
  have he := hr ((range (d.dualMap.baseChange S)).mkQ ψ)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  have hm := d.map_range_baseChange_dualMap_le (A := S) (Submodule.mem_map_of_mem he)
  obtain ⟨g, hg⟩ := hm
  rw [map_smul] at hg
  rw [Module.Dual.baseChangeEvaluationEquiv_apply]
  change (Module.Dual.baseChangeEvaluation ψ) (r • x.val) =
    (Module.Dual.baseChangeEvaluation ψ) 0
  rw [map_zero, map_smul, ← LinearMap.smul_apply, ← hg, dualMap_apply,
    mem_ker.mp x.property, map_zero]

/-- If solutions act jointly surjectively on a faithful target, the base
map factors through the closed solution locus. No fibre bound is needed. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective
    {V W : Type*} [AddCommMonoid V] [Module S V] [AddCommGroup W] [Module S W]
    [FaithfulSMul S W] (f : ker (d.baseChange S) ⊗[S] V →ₗ[S] W) (hf : Function.Surjective f) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  rw [← Ideal.map_eq_bot_iff_le_ker]
  apply le_bot_iff.mp
  rw [← Module.annihilator_eq_bot.mpr (inferInstance : FaithfulSMul S W)]
  refine (d.map_fittingIdeal_coker_dualMap_le_annihilator_ker S).trans
    (le_trans ?_ (f.annihilator_le_of_surjective hf))
  intro r hr
  exact (Module.isTorsionBy_iff_mem_annihilator S _).mp
    (TauCeti.isTorsionBy_tensorProduct_left (R := S) (N := V)
      ((Module.isTorsionBy_iff_mem_annihilator S _).mpr hr))

end LinearMap
