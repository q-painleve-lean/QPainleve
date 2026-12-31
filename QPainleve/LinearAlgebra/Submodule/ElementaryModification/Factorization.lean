/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.LinearAlgebra.Submodule.ElementaryModification.Basic
import TauCeti.RingTheory.Ideal.Colon

/-!
# Scalar factorizations through injective linear maps

An injection admits a unique complementary factor for a scalar precisely
when all scalar multiples lie in its range. Over a ring this says that
the scalar annihilates its cokernel.
For a pulled-back flag the range test takes place downstairs.
-/

public section

namespace LinearMap

section Semiring

variable {L N P : Type*} [CommSemiring L] [AddCommMonoid N] [Module L N]
  [AddCommMonoid P] [Module L P] {X : N →ₗ[L] P} {f : L}

/-- A factorization of scalar multiplication puts every multiple in the range. -/
theorem smul_mem_range_of_comp_eq_smul {Y : P →ₗ[L] N} (h : X ∘ₗ Y = f • LinearMap.id)
    (p : P) : f • p ∈ range X :=
  ⟨Y p, LinearMap.congr_fun h p⟩

/-- An injection admits a unique backward arrow with both composites equal to
scalar multiplication precisely when all scalar multiples lie in its range. -/
theorem existsUnique_comp_eq_smul_iff_forall_smul_mem_range (hX : Function.Injective X) :
    (∃! Y : P →ₗ[L] N, X ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ X = f • LinearMap.id) ↔
      ∀ p, f • p ∈ range X := by
  constructor
  · rintro ⟨Y, ⟨h, -⟩, -⟩
    exact smul_mem_range_of_comp_eq_smul h
  · intro h
    obtain ⟨Y, hXY, hYX⟩ := exists_mul_factor_of_injective hX h
    have hcomp : X ∘ₗ Y = f • LinearMap.id := LinearMap.ext hXY
    exact ⟨Y, ⟨hcomp, LinearMap.ext hYX⟩, fun Z hZ ↦
      (cancel_left hX).mp (hZ.1.trans hcomp.symm)⟩

/-- A square on forward arrows determines a square on backward arrows.
Only the receiving forward arrow has to be injective. -/
theorem comp_eq_comp_of_comp_eq_smul {N' P' : Type*} [AddCommMonoid N'] [Module L N']
    [AddCommMonoid P'] [Module L P'] {X' : N' →ₗ[L] P'} {Y : P →ₗ[L] N} {Y' : P' →ₗ[L] N'}
    {a : N →ₗ[L] N'} {b : P →ₗ[L] P'} (hX' : Function.Injective X')
    (h : X ∘ₗ Y = f • LinearMap.id) (h' : X' ∘ₗ Y' = f • LinearMap.id) (hsq : X' ∘ₗ a = b ∘ₗ X) :
    a ∘ₗ Y = Y' ∘ₗ b := by
  apply (cancel_left hX').mp
  rw [← comp_assoc, hsq, comp_assoc, h, ← comp_assoc b Y' X', h',
    comp_smul, smul_comp, comp_id, id_comp]

section Flag

variable (hX : Function.Injective X) {C : Type*} [AddCommMonoid C] [Module L C] {π : P →ₗ[L] C}
  {U V : Submodule L C} (hπ : Function.Surjective π) (h : U ≤ V)

include hπ in
/-- The factorization through a pulled-back inclusion exists uniquely if and only
if the scalar sends the larger submodule into the smaller one downstairs. -/
theorem existsUnique_comp_eq_smul_comap_iff_forall_smul_mem :
    let i := Submodule.inclusion (Submodule.comap_mono (f := π) h)
    (∃! Y : V.comap π →ₗ[L] U.comap π, i ∘ₗ Y = f • LinearMap.id ∧
      Y ∘ₗ i = f • LinearMap.id) ↔
      ∀ c ∈ V, f • c ∈ U := by
  dsimp only
  rw [existsUnique_comp_eq_smul_iff_forall_smul_mem_range (Submodule.inclusion_injective _),
    Submodule.range_inclusion, hπ.forall]
  simp only [Subtype.forall, Submodule.mem_comap, Submodule.subtype_apply, map_smul]

include hX hπ in
/-- At the last edge of a flag, use the given injection `X` itself as
the map onto the kernel. Its corestriction to the inverse image of `U`
admits a unique backward arrow exactly when `f` kills `U`. -/
theorem existsUnique_comp_eq_smul_codRestrict_iff_mem_annihilator
    (hex : Function.Exact X π) (U : Submodule L C) :
    let i := X.codRestrict (U.comap π) fun x ↦
      show π (X x) ∈ U from (hex.apply_apply_eq_zero x).symm ▸ U.zero_mem
    (∃! Y : U.comap π →ₗ[L] N, i ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L U := by
  intro i
  have hi : Function.Injective i :=
    Function.Injective.of_comp (f := (U.comap π).subtype) (g := i) hX
  rw [existsUnique_comp_eq_smul_iff_forall_smul_mem_range hi, range_codRestrict,
    ← hex.linearMap_ker_eq, ← Submodule.submoduleOf, ← ker_submoduleComap,
    Module.mem_annihilator, (π.submoduleComap_surjective_of_surjective U hπ).forall]
  simp only [mem_ker, map_smul]

end Flag

end Semiring

variable {L N P : Type*} [CommRing L] [AddCommMonoid N] [Module L N]
  [AddCommGroup P] [Module L P] {X : N →ₗ[L] P} {f : L}

/-- A scalar factoring through a linear map annihilates its cokernel. -/
theorem mem_annihilator_cokernel {Y : P →ₗ[L] N} (h : X ∘ₗ Y = f • LinearMap.id) :
    f ∈ Module.annihilator L (P ⧸ range X) :=
  Submodule.mem_annihilator_quotient_iff.mpr (smul_mem_range_of_comp_eq_smul h)

variable (hX : Function.Injective X)

include hX in
/-- An injection admits a unique backward map with both composites equal to
multiplication by a scalar precisely when that scalar kills the cokernel. -/
theorem existsUnique_comp_eq_smul_iff_mem_annihilator_cokernel :
    (∃! Y : P →ₗ[L] N, X ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ X = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (P ⧸ range X) := by
  rw [existsUnique_comp_eq_smul_iff_forall_smul_mem_range hX,
    Submodule.mem_annihilator_quotient_iff]

section Flag

variable {L P C : Type*} [CommRing L] [AddCommMonoid P] [Module L P]
  [AddCommGroup C] [Module L C] {π : P →ₗ[L] C} {f : L}
  {U V : Submodule L C} (hπ : Function.Surjective π) (h : U ≤ V)

include hπ in
/-- The factorization criterion for the inverse images can be tested on the
original flag, including when its last step is zero. -/
theorem existsUnique_comp_eq_smul_comap_iff_mem_annihilator_subquotient :
    let i := Submodule.inclusion (Submodule.comap_mono (f := π) h)
    (∃! Y : V.comap π →ₗ[L] U.comap π, i ∘ₗ Y = f • LinearMap.id ∧
      Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (V.Subquotient U) := by
  refine (existsUnique_comp_eq_smul_comap_iff_forall_smul_mem (f := f) hπ h).trans ?_
  rw [Submodule.annihilator_subquotient, Submodule.mem_colon]
  rfl

end Flag

end LinearMap
