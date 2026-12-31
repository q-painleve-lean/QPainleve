/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Faithful
public import QPainleve.RingTheory.Flat.FaithfullyFlat.Tensor
import QPainleve.LinearAlgebra.Dual.Annihilator
import QPainleve.LinearAlgebra.Dual.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant

/-! # The Fitting condition from surjective evaluations -/

public section

open Function Module TauCeti TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (B : Submodule R (Dual R M))

local notation "C" => (Dual R M ⧸ range d.dualMap)

section

variable (S T : Type*) [CommSemiring S] [Algebra R S]
    [CommSemiring T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- A single surjective solution satisfying extra equations forces the
augmented Fitting ideal to vanish, without a bound on fibre dimensions. -/
theorem fittingIdeal_range_dualMap_sup_le_ker_of_surjective_apply
    {V W : Type*} [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W]
    [Module S W] [IsScalarTower S T W] [FaithfulSMul S W]
    (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W) {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T))
    (hb : Surjective (b x)) (h : ∀ φ ∈ B, Module.Dual.baseChange T φ x = 0) :
    fittingIdeal R (Dual R M ⧸ (range d.dualMap ⊔ B)) 0 ≤ RingHom.ker (algebraMap R S) := by
  refine fittingIdeal_zero_le_annihilator.trans
    (Submodule.annihilator_quotient_dual_le_ker_of_surjective S ?_ b hb)
  change range d.dualMap ⊔ B ≤ ker ((Module.Dual.baseChange T).flip x)
  exact sup_le (d.range_dualMap_le_ker_baseChange_flip hx) h

/-- A single solution over `T` acting surjectively on a target faithful
over `S` forces the Fitting condition over `S`. No geometric hypotheses
or flatness are needed. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective_apply {V W : Type*}
    [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W] [Module S W]
    [IsScalarTower S T W] [FaithfulSMul S W] (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W)
    {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T)) (h : Surjective (b x)) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  rw [← fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (sup_bot_eq (range d.dualMap)))]
  apply d.fittingIdeal_range_dualMap_sup_le_ker_of_surjective_apply ⊥ S T b hx h
  simp

end

variable (S T : Type*) [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- Joint surjectivity of the solutions computed on a faithfully flat
cover forces the Fitting condition downstairs. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective_of_faithfullyFlat
    {V W : Type*} [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module R W]
    [Module.FaithfullyFlat S T] [FaithfulSMul S (S ⊗[R] W)]
    (f : ker (d.baseChange T) ⊗[T] V →ₗ[T] T ⊗[R] W) (h : Surjective f) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  have := Module.FaithfullyFlat.faithfulSMul_tensorProduct R S T W
  exact d.fittingIdeal_coker_dualMap_le_ker_of_surjective S T f h

end LinearMap
