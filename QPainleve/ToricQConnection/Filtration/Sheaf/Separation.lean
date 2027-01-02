/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint.Affine
public import QPainleve.Algebra.QuantumTorus.WeightAction.Separation
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Joint separation from a quantum torus action on affine sections -/

public section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti Multiplicative
open AlgebraicGeometry.Scheme.Modules.Filtration
open TwistedMonoidAlgebra (of)

universe u

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2} {R : CommRingCat.{u}} {q : Rˣ}
    {M : (Spec R).Modules} [M.IsQuasicoherent] {I : Type*} [Finite I]
    {P : I → ℤ → Subobject M} {v : I → N}

local notation "F" => fun i n ↦ LinearMap.range
  (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor (Subobject.arrow (P i n))))

/-- One cut whose diagonal has flat cokernel and finite kernel on sections rules
out a common geometric kernel. No projectivity of that kernel or flatness of the
principal parts is needed to deduce finiteness after scalar extension. -/
theorem jointlySeparated_of_flat_cokernel_cut
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R (moduleSpecΓFunctor.obj M))
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent)
    (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      ¬ IsOfFinOrder (algebraMap R K (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, ((F) i j).map (ρ (of (ofAdd m))) ≤ (F) i (j + m (v i)))
    (l : I → ℤ)
    [hflat : Module.Flat R ((∀ i, moduleSpecΓFunctor.obj M ⧸ (F) i (l i)) ⧸
      LinearMap.range (filtrationDiagonal (F) l))]
    (hf : Module.Finite R (intersectionStep (F) l)) :
    JointlySeparated P := by
  rw [jointlySeparated_iff_baseChange hP]
  intro K _ _ _
  have : Module.Finite K (intersectionStep (fun i j ↦ ((F) i j).baseChange K) l) := by
    rw [filtrationDiagonal_def] at hflat
    rw [intersectionStep_def] at hf ⊢
    rw [← baseChange_iInf_of_flat_cokernel_pi_mkQ K (fun i ↦ (F) i (l i)),
      ← Submodule.range_subtype (⨅ i, (F) i (l i)),
      ← LinearMap.range_baseChange]
    infer_instance
  exact iInf_iInf_baseChange_eq_bot ρ (hq K) hF l

/-- One surjective cut with finite kernel on sections rules out a common
geometric kernel. No projectivity of that kernel or flatness of the
principal parts is needed to deduce finiteness after scalar extension. -/
theorem jointlySeparated_of_surjective_cut
    (ρ : OrientedTorus o hN q →ₐ[R] Module.End R (moduleSpecΓFunctor.obj M))
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent)
    (hq : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      ¬ IsOfFinOrder (algebraMap R K (q : R)))
    (hF : ∀ (m : Dual ℤ N) i j, ((F) i j).map (ρ (of (ofAdd m))) ≤ (F) i (j + m (v i)))
    (l : I → ℤ) (hs : Function.Surjective (filtrationDiagonal (F) l))
    (hf : Module.Finite R (intersectionStep (F) l)) :
    JointlySeparated P := by
  have : Module.Flat R ((∀ i, moduleSpecΓFunctor.obj M ⧸ (F) i (l i)) ⧸
      LinearMap.range (filtrationDiagonal (F) l)) := by
    rw [LinearMap.range_eq_top.mpr hs]
    infer_instance
  exact jointlySeparated_of_flat_cokernel_cut ρ hP hq hF l hf

end QPainleve.IntegralTorus
