/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Weight.Basic
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import QPainleve.RingTheory.Pure.BaseChange
import QPainleve.ToricQConnection.Filtration.ScalarExtension
import QPainleve.ToricQConnection.Filtration.Descent

/-!
# Scalar extension and detection for weight filtrations
-/

public noncomputable section

open Submodule

namespace QPainleve.ToricQConnection

open TensorProduct

namespace HasWeightFiltration

universe w z

section Scalar

variable {A : Type*} [CommSemiring A] (B : Type*) [CommRing B] [Algebra A B]
    {U V : Type*} [AddCommMonoid U] [Module A U] [AddCommGroup V] [Module A V]

/-- Difference between the action of a section and its evaluated scalar action. -/
private def scalarDefect (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) :
    U →ₗ[A] Module.End A V :=
  a - p.smulRight (c • LinearMap.id)

private theorem scalarDefect_apply (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A)
    (u : U) (v : V) :
    scalarDefect a p c u v = a u v - (p u * c) • v := by
  simp [scalarDefect, mul_smul]

/-- The bilinear difference with the scalar action commutes with extension of scalars. -/
private theorem scalarDefect_baseChange (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) :
    (scalarDefect a p c).baseChange₂ B =
      scalarDefect (a.baseChange₂ B) (Module.Dual.baseChange B p) (algebraMap A B c) := by
  ext u v
  simp [scalarDefect_apply, Module.Dual.baseChange_apply_tmul, mul_smul, algebraMap_smul,
    tmul_sub, tmul_smul]

/-- Express a scalar condition as containment of the image of a bilinear map. -/
private theorem scalarDefect_le_iff (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A)
    (P Q : Submodule A V) :
    map₂ (scalarDefect a p c) ⊤ P ≤ Q ↔
      ∀ x ∈ P, ∀ b : U, a b x - (p b * c) • x ∈ Q := by
  rw [map₂_le]
  simp only [mem_top, forall_true_left, scalarDefect_apply]
  exact ⟨fun h x hx b ↦ h b x hx, fun h b x hx ↦ h x hx b⟩

end Scalar

variable {A : Type*} [CommRing A] (B : Type*) [CommRing B] [Algebra A B]
    {U V : Type*} [AddCommMonoid U] [Module A U] [AddCommGroup V] [Module A V]

/-- A pure extension detects the scalar condition on all sections. -/
private theorem scalarDefect_le_baseChange_iff (hp : (Algebra.linearMap A B).IsPure)
    (a : U →ₗ[A] Module.End A V) (p : Module.Dual A U) (c : A) (P Q : Submodule A V) :
    (∀ x ∈ P.baseChange B, ∀ b : B ⊗[A] U,
      a.baseChange₂ B b x - (Module.Dual.baseChange B p b * algebraMap A B c) • x ∈
        Q.baseChange B) ↔
    ∀ x ∈ P, ∀ b : U, a b x - (p b * c) • x ∈ Q := by
  rw [← scalarDefect_le_iff, ← scalarDefect_le_iff, ← scalarDefect_baseChange,
    ← baseChange_top (A := B) (R := A) (M := U), ← baseChange_map₂]
  exact ⟨fun h x hx ↦ (one_tmul_mem_baseChange_iff_of_isPure hp Q x).mp
    (h (tmul_mem_baseChange_of_mem 1 hx)), baseChange_mono B⟩

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι Λ : Type*} [Fintype ι] {L : Λ → Type*}
    [∀ l, AddCommMonoid (L l)] [∀ l, Module R (L l)]
    {a : ∀ l, L l →ₗ[R] Module.End R M} {wgt : Λ → ι → ℤ}
    {β : ι → Λ} {p : ∀ i, L (β i) →ₗ[R] R}
    {d : ι → ℤ} {q : Rˣ} {P : ι → ℤ → Submodule R M}

/-- The two bilinear tests and all window conditions persist after any extension. -/
theorem baseChange (hp : HasWeightFiltration.{w} a wgt β p d q P)
    (S : Type w) [CommRing S] [Algebra R S] :
    HasWeightFiltration.{w} (L := fun l ↦ S ⊗[R] L l) (fun l ↦ (a l).baseChange₂ S) wgt β
      (fun i ↦ Module.Dual.baseChange S (p i)) d (Units.map (algebraMap R S) q)
      (fun i n ↦ (P i n).baseChange S) where
  toUniversalSteps := hp.toUniversalSteps.baseChange S
  homogeneous l i n := by
    rw [← baseChange_top (A := S) (R := R) (M := L l), ← baseChange_map₂, hp.homogeneous]
  scalar i n := by
    rw [← map_zpow, Units.coe_map, ← scalarDefect_le_iff]
    erw [← scalarDefect_baseChange S (a (β i)) (p i) (q ^ n : Rˣ),
      ← baseChange_top (A := S) (R := R) (M := L (β i)), ← baseChange_map₂]
    exact baseChange_mono S ((scalarDefect_le_iff _ _ _ _ _).mpr (hp.scalar i n))

/-- Test the conditions over a faithfully flat extension without a choice of frames. -/
theorem of_baseChange {S : Type z} [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S]
    (hp : HasWeightFiltration.{max w z} (L := fun l ↦ S ⊗[R] L l)
      (fun l ↦ (a l).baseChange₂ S) wgt β (fun i ↦ Module.Dual.baseChange S (p i)) d
      (Units.map (algebraMap R S) q) (fun i n ↦ (P i n).baseChange S)) :
    HasWeightFiltration.{w} a wgt β p d q P where
  toUniversalSteps := UniversalSteps.of_baseChange (S := S) hp.toUniversalSteps
  homogeneous l i n := by
    apply baseChange_injective (A := S)
    rw [baseChange_map₂, baseChange_top, hp.homogeneous]
  scalar i n := by
    apply (scalarDefect_le_baseChange_iff S (Module.FaithfullyFlat.isPure_linearMap R S)
      _ _ _ _ _).mp
    simpa only [← map_zpow, Units.coe_map] using! hp.scalar i n

end HasWeightFiltration

end QPainleve.ToricQConnection
