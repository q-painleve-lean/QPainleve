/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Faithful
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Generator

/-! # The Fitting condition from surjective evaluations -/

public section

open Function Module TauCeti TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M]
    (d : M →ₗ[R] N) (S T : Type*) [CommRing S] [Algebra R S]
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- A single solution over `T` acting surjectively on a target faithful
over `S` forces the Fitting condition over `S`. No geometric hypotheses
or flatness are needed. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective_apply {V W : Type*}
    [AddCommMonoid V] [Module T V] [AddCommMonoid W] [Module T W] [Module S W]
    [IsScalarTower S T W] [FaithfulSMul S W] (b : T ⊗[R] M →ₗ[T] V →ₗ[T] W)
    {x : T ⊗[R] M} (hx : x ∈ ker (d.baseChange T)) (h : Surjective (b x)) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  apply d.fittingIdeal_coker_dualMap_le_ker_of_surjective S T
    (TensorProduct.lift (b.comp (ker (d.baseChange T)).subtype))
  exact surjective_lift_of_surjective_apply _ (x := ⟨x, hx⟩) h

/-- Joint surjectivity of the solutions computed on a faithfully flat
cover forces the Fitting condition downstairs. -/
theorem fittingIdeal_coker_dualMap_le_ker_of_surjective_lift_baseChange₂_of_faithfullyFlat
    {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    [Module.FaithfullyFlat S T] [FaithfulSMul S (S ⊗[R] W)]
    (b : M →ₗ[R] V →ₗ[R] W)
    (h : Surjective (TensorProduct.lift ((b.baseChange₂ T).comp (ker (d.baseChange T)).subtype))) :
    fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  let e := AlgebraTensorModule.cancelBaseChange R S T T W
  have : FaithfulSMul S (T ⊗[S] (S ⊗[R] W)) := FaithfulSMul.of_injective _
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := S) (B := T) (S ⊗[R] W))
  have : FaithfulSMul S (T ⊗[R] W) :=
    FaithfulSMul.of_injective (e.restrictScalars S) e.injective
  exact d.fittingIdeal_coker_dualMap_le_ker_of_surjective S T _ h

end LinearMap
