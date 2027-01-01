/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.PowerTorsion
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Algebra.Tower

/-!
# Comparing extensions over a parameter and over the coefficients

For a square of coefficient algebras and parameter rings, it suffices
that both residue rings come from the coefficients and that the target
parameter is regular. The square itself need not be a pushout.
-/

public section

open TensorProduct Function

namespace IsBaseChange

variable {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] [Algebra R C] [Algebra S C] [Algebra B C]
    [IsScalarTower R B C] [IsScalarTower R S C] {x : B}

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private theorem exists_dvd_sub_tmul (h : ∀ b : B, ∃ r : R, x ∣ b - algebraMap R B r)
    (z : B ⊗[R] S) :
    ∃ s : S, algebraMap B (B ⊗[R] S) x ∣ z - 1 ⊗ₜ[R] s := by
  induction z with
  | tmul b s =>
    obtain ⟨r, c, hc⟩ := h b
    refine ⟨r • s, c ⊗ₜ[R] s, ?_⟩
    rw [← smul_tmul, Algebra.smul_def, mul_one, ← sub_tmul, hc]
    simp
  | add z w hz hw =>
    obtain ⟨s, hs⟩ := hz
    obtain ⟨t, ht⟩ := hw
    exact ⟨s + t, by rw [tmul_add, add_sub_add_comm]; exact dvd_add hs ht⟩

variable {M N : Type*} [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module S N] [Module B N] [Module C N]
    [IsScalarTower R B N] [IsScalarTower B C N] [IsScalarTower S C N] [IsScalarTower R S N]
    {f : M →ₗ[B] N}

/-- If coefficients cover the source residue ring and identify the target
residue ring, extending a power-torsion module to the target parameter
ring is the same as extending just the coefficients. -/
private theorem restrictScalars_of_isTorsion'_powers (hf : IsBaseChange C f)
    (ht : Module.IsTorsion' M (Submonoid.powers x)) (hreg : IsSMulRegular C x)
    (hB : ∀ b : B, ∃ r : R, x ∣ b - algebraMap R B r)
    (hinj : ∀ s : S, algebraMap B C x ∣ algebraMap S C s → s = 0)
    (hsurj : ∀ c : C, ∃ s : S, algebraMap B C x ∣ c - algebraMap S C s) :
    IsBaseChange S (f.restrictScalars R) := by
  let D := B ⊗[R] S
  let g : D →ₐ[B] C := Algebra.TensorProduct.lift (Algebra.ofId B C)
    (IsScalarTower.toAlgHom R S C) fun _ _ ↦ Commute.all _ _
  let : Algebra D C := g.toRingHom.toAlgebra
  have : IsScalarTower B D C := IsScalarTower.of_algebraMap_eq fun b ↦ (g.commutes b).symm
  have gs (s : S) : algebraMap D C (1 ⊗ₜ[R] s) = algebraMap S C s := by
    change algebraMap B C 1 * algebraMap S C s = _
    rw [map_one, one_mul]
  have : IsScalarTower S D C := IsScalarTower.of_algebraMap_eq fun s ↦ (gs s).symm
  let := Module.compHom N (algebraMap D C)
  have : IsScalarTower D C N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower B D N := g.isScalarTower_compHom
  have : IsScalarTower S D N := IsScalarTower.of_algebraMap_smul fun s n ↦ by
    rw [← algebraMap_smul C, ← IsScalarTower.algebraMap_apply, algebraMap_smul]
  apply IsBaseChange.restrictScalars_of_isPushout (S' := D)
  refine hf.of_isTorsion'_powers ht ?_ ?_ ?_
  · rwa [← isSMulRegular_algebraMap_iff C, ← IsScalarTower.algebraMap_apply,
      isSMulRegular_algebraMap_iff]
  · intro z hz
    obtain ⟨s, hs⟩ := exists_dvd_sub_tmul hB z
    have h := map_dvd (algebraMap D C) hs
    rw [map_sub, gs, ← IsScalarTower.algebraMap_apply] at h
    have he := hinj s ((dvd_sub_right hz).mp h)
    simpa only [he, tmul_zero, sub_zero] using hs
  · intro c
    obtain ⟨s, hs⟩ := hsurj c
    exact ⟨1 ⊗ₜ[R] s, by rwa [gs]⟩

/-- A square that preserves the residue rings in the indicated sense
detects as well as preserves scalar extension on power torsion.
No torsion hypothesis on the comparison target is necessary. -/
theorem restrictScalars_iff_of_isTorsion'_powers (f : M →ₗ[B] N)
    (ht : Module.IsTorsion' M (Submonoid.powers x)) (hreg : IsSMulRegular C x)
    (hB : ∀ b : B, ∃ r : R, x ∣ b - algebraMap R B r)
    (hinj : ∀ s : S, algebraMap B C x ∣ algebraMap S C s → s = 0)
    (hsurj : ∀ c : C, ∃ s : S, algebraMap B C x ∣ c - algebraMap S C s) :
    IsBaseChange S (f.restrictScalars R) ↔ IsBaseChange C f := by
  refine ⟨of_restrictScalars ?_, fun hf ↦ hf.restrictScalars_of_isTorsion'_powers ht hreg
    hB hinj hsurj⟩
  exact (TensorProduct.isBaseChange B M C).restrictScalars_of_isTorsion'_powers
    ht hreg hB hinj hsurj

end IsBaseChange
