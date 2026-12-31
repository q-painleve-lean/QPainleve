/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
import TauCeti.Algebra.Module.LinearMap.End
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Base change of linear forms
-/

public section

open Module

namespace Module.Dual

/-- Linear forms on an extension of a projective module lift across
any surjection of coefficient rings. -/
theorem baseChange_surjective_of_surjective {R S M : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [Projective R M]
    (hs : Function.Surjective (algebraMap R S)) :
    Function.Surjective (baseChange S (R := R) (V := M)) := by
  intro f
  obtain ⟨g, hg⟩ := projective_lifting_property (Algebra.linearMap R S)
    ((LinearMap.liftBaseChangeEquiv S).symm f) hs
  refine ⟨g, (LinearMap.liftBaseChangeEquiv S).symm.injective ?_⟩
  rw [← hg]
  ext x
  simp [Algebra.smul_def]

open TensorProduct

/-- An isomorphism to the base ring evaluates to a unit on the generator of
any frame after extension of scalars. -/
theorem isUnit_eval_one {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {V : Type*} [AddCommMonoid V] [Module R V]
    (e : S ≃ₗ[S] S ⊗[R] V) (p : V ≃ₗ[R] R) :
    IsUnit (baseChange S p.toLinearMap (e 1)) :=
  ((e.trans (LinearEquiv.baseChange R S _ _ p)).trans
    (AlgebraTensorModule.rid R S S)).isUnit_apply_one

/-- Extending an invertible linear evaluation gives an invertible evaluation. -/
theorem bijective_baseChange {R V : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] {p : Module.Dual R V} (hp : Function.Bijective p)
    (S : Type*) [CommSemiring S] [Algebra R S] :
    Function.Bijective (Module.Dual.baseChange S p) :=
  ((LinearEquiv.ofBijective p hp).baseChange R S V R ≪≫ₗ AlgebraTensorModule.rid R S S).bijective

end Module.Dual

open scoped TensorProduct
open Submodule TauCeti

namespace LinearMap

variable {R S M ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid M] [Module R M] {P : ι → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] [∀ i, Projective R (P i)]

/-- A solution after base change kills every form in the image of the dual map. -/
theorem range_dualMap_le_ker_baseChange_flip {N : Type*} [AddCommMonoid N] [Module R N]
    (d : M →ₗ[R] N) {x : S ⊗[R] M} (hx : x ∈ ker (d.baseChange S)) :
    range d.dualMap ≤ ker ((Module.Dual.baseChange S).flip x) := by
  rintro _ ⟨φ, rfl⟩
  rw [mem_ker, flip_apply, dualMap_apply', ← Module.Dual.baseChangeEvaluation_one_tmul,
    ← Module.Dual.baseChangeEvaluation_one_tmul_baseChange, mem_ker.mp hx, map_zero]

/-- Evaluating the sum of the dual images modulo an ideal is equivalent
to testing the images of the individual maps modulo the same ideal. -/
theorem forall_mem_iSup_range_dualMap_baseChange_iff (e : ∀ i, M →ₗ[R] P i)
    (J : Ideal S) (x : S ⊗[R] M) :
    (∀ φ ∈ ⨆ i, range (e i).dualMap, Module.Dual.baseChange S φ x ∈ J) ↔
      ∀ i, (e i).baseChange S x ∈ J • (⊤ : Submodule S (S ⊗[R] P i)) := by
  change (⨆ i, range (e i).dualMap) ≤
    Submodule.comap ((Module.Dual.baseChange S).flip x) (J.restrictScalars R) ↔ _
  rw [iSup_le_iff]
  apply forall_congr'
  intro i
  rw [← Module.Dual.forall_baseChange_apply_mem_iff]
  rw [range_le_iff_comap, eq_top_iff]
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_top, forall_true_left,
    mem_comap, restrictScalars_mem, flip_apply, dualMap_apply',
    ← Module.Dual.baseChangeEvaluation_one_tmul,
    Module.Dual.baseChangeEvaluation_one_tmul_baseChange]

/-- Over every algebra the forms in the dual image of a map into a
projective module detect its kernel. -/
theorem mem_ker_baseChange_iff_forall_mem_range_dualMap
    {N : Type*} [AddCommMonoid N] [Module R N] [Projective R N]
    (d : M →ₗ[R] N) (x : S ⊗[R] M) :
    x ∈ ker (d.baseChange S) ↔
      ∀ φ ∈ range d.dualMap, Module.Dual.baseChange S φ x = 0 := by
  simpa only [iSup_const, Ideal.mem_bot, bot_smul, mem_bot, forall_const, mem_ker] using
    (forall_mem_iSup_range_dualMap_baseChange_iff (fun _ : Unit ↦ d) ⊥ x).symm

/-- A submodule of parameters satisfies every extended dual equation
exactly when each extended map vanishes on the submodule. -/
theorem forall_mem_iSup_range_dualMap_baseChange_eq_zero_iff
    (e : ∀ i, M →ₗ[R] P i) (L : Submodule S (S ⊗[R] M)) :
    (∀ x ∈ L, ∀ φ ∈ ⨆ i, range (e i).dualMap, Module.Dual.baseChange S φ x = 0) ↔
      ∀ i, L ≤ ker ((e i).baseChange S) := by
  simp_rw [← Ideal.mem_bot, forall_mem_iSup_range_dualMap_baseChange_iff, bot_smul,
    mem_bot, IsMemLE.le_iff_mem_imp_mem, mem_ker]
  exact ⟨fun h i x hx ↦ h x hx i, fun h _ hx i ↦ h i hx⟩

end LinearMap
