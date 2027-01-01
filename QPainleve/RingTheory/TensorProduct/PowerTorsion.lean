/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.FormalGlueing.Torsion
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Scalar extension of modules supported on a principal divisor

When a ring extension preserves the first quotient and the new parameter
is regular, it leaves all modules killed elementwise by powers of the
parameter unchanged. This works even for non-flat extensions.
-/

public section

open Function Submodule TensorProduct
open scoped Pointwise

namespace IsBaseChange

variable {B C M N : Type*} [CommRing B] [CommRing C] [Algebra B C]
    [AddCommGroup M] [Module B M] [AddCommMonoid N] [Module B N] [Module C N]
    [IsScalarTower B C N] {f : M →ₗ[B] N} {x : B}

/-- Scalar extension is bijective on power torsion if the comparison
is an isomorphism modulo the parameter and the parameter is regular
on the target ring. -/
theorem bijective_of_isTorsion'_powers (hf : IsBaseChange C f)
    (ht : Module.IsTorsion' M (Submonoid.powers x)) (hreg : IsSMulRegular C x)
    (hinj : ∀ b : B, algebraMap B C x ∣ algebraMap B C b → x ∣ b)
    (hsurj : ∀ c : C, ∃ b : B, algebraMap B C x ∣ c - algebraMap B C b) :
    Bijective f := by
  have hdvd : ((x • ⊤ : Submodule B C).comap (Algebra.linearMap B C)) ≤ x • ⊤ := by
    intro b hb
    simp only [mem_comap, Algebra.linearMap_apply, mem_smul_pointwise_iff_exists,
      mem_top, true_and, Algebra.smul_def] at hb ⊢
    obtain ⟨a, ha⟩ := hb
    obtain ⟨b', hb'⟩ := hinj b ⟨a, ha.symm⟩
    exact ⟨b', hb'.symm⟩
  have hpow (n : ℕ) (b : B) (hb : algebraMap B C x ^ n ∣ algebraMap B C b) :
      x ^ n ∣ b := by
    obtain ⟨a, ha⟩ := hb
    have h := hreg.comap_pow_smul_top_le hdvd n (show algebraMap B C b ∈
        (x ^ n • ⊤ : Submodule B C) from
      (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨a, trivial, by
        rw [Algebra.smul_def, map_pow, ha]⟩)
    obtain ⟨b', _, hb'⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp h
    exact ⟨b', hb'.symm⟩
  have hφ : Bijective (TensorProduct.mk B C M 1) := by
    apply TauCeti.tensorProduct_mk_bijective_of_isTorsion' _ ht
    intro n
    rw [← Ideal.span_singleton_pow]
    have h := Ideal.quotientMap_pow_bijective (algebraMap B C) rfl hsurj n (hpow n)
    exact Ideal.quotientMap_bijective_of_eq (by
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton]) h
  convert hf.equiv.bijective.comp hφ using 1
  ext m
  simp [IsBaseChange.equiv_tmul]

variable {D : Type*} [CommRing D] [Algebra B D] [Algebra D C]
    [IsScalarTower B D C] [Module D N] [IsScalarTower B D N] [IsScalarTower D C N]

/-- In a tower, an extension to the top is already an extension to the
middle ring on power torsion if the last step preserves the first jet. -/
theorem of_isTorsion'_powers (hf : IsBaseChange C f)
    (ht : Module.IsTorsion' M (Submonoid.powers x))
    (hreg : IsSMulRegular C (algebraMap B D x))
    (hinj : ∀ b : D, algebraMap B C x ∣ algebraMap D C b → algebraMap B D x ∣ b)
    (hsurj : ∀ c : C, ∃ b : D, algebraMap B C x ∣ c - algebraMap D C b) :
    IsBaseChange D f := by
  have hg : IsBaseChange C (f.liftBaseChange D) := by
    refine (TensorProduct.isBaseChange B M D).of_comp ?_
    convert hf using 1
    ext m
    simp
  have ht' := ht.baseChange D
  rw [Algebra.algebraMapSubmonoid_powers] at ht'
  rw [iff_liftBaseChange_bijective]
  exact hg.bijective_of_isTorsion'_powers ht' hreg
    (by rwa [← IsScalarTower.algebraMap_apply]) (by rwa [← IsScalarTower.algebraMap_apply])

end IsBaseChange
