/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Basic
public import TauCeti.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.Ideal.Colon

/-!
# Cokernels under central base change

For a map of modules over an `R`-algebra `L`, extension of coefficients to
an arbitrary `R`-algebra `S` commutes with cokernels as `S ⊗[R] L`-modules.
Flatness of the cokernel over `R` suffices to preserve injectivity.
-/

public section

open LinearMap
open scoped TensorProduct

namespace TauCeti.CentralBaseChange

attribute [local instance low] TauCeti.CentralBaseChange.module

variable {R L N P : Type*} [CommRing R] [Ring L] [Algebra R L]
  [AddCommGroup N] [Module R N] [Module L N] [IsScalarTower R L N]
  [AddCommGroup P] [Module R P] [Module L P] [IsScalarTower R L P]
  {X : N →ₗ[L] P} (S : Type*) [CommRing S] [Algebra R S]

/-- An injection remains injective after central base change if its
cokernel is flat over the original coefficient ring. -/
theorem map_injective_of_flat_cokernel [Module.Flat R (P ⧸ range X)]
    (hX : Function.Injective X) :
    Function.Injective (map (A := R) S X) := by
  rw [coe_map]
  exact lTensor_injective_of_exact_of_flat ((range X).mkQ.restrictScalars R)
    (Submodule.mkQ_surjective _) (X.restrictScalars R) hX (exact_map_mkQ_range X) S

/-- The cokernel of the extended map is the extension of the cokernel, even
without a flatness assumption. -/
noncomputable def cokernelMapEquiv (X : N →ₗ[L] P) :
    ((S ⊗[R] P) ⧸ range (map (A := R) S X)) ≃ₗ[S ⊗[R] L] S ⊗[R] (P ⧸ range X) :=
  Function.Exact.linearEquivOfSurjective
    (map_exact (A := R) S (exact_map_mkQ_range X) (Submodule.mkQ_surjective _))
    (map_surjective S (Submodule.mkQ_surjective _))

@[simp] theorem cokernelMapEquiv_mk (z : S ⊗[R] P) :
    cokernelMapEquiv (R := R) S X (Submodule.Quotient.mk z) =
      map (A := R) S (range X).mkQ z := by rfl

@[simp] theorem cokernelMapEquiv_symm_tmul_mk (s : S) (p : P) :
    (cokernelMapEquiv (R := R) S X).symm (s ⊗ₜ[R] (Submodule.Quotient.mk p : P ⧸ range X)) =
      Submodule.Quotient.mk (s ⊗ₜ[R] p) := by
  rw [LinearEquiv.symm_apply_eq, cokernelMapEquiv_mk, map_tmul, Submodule.mkQ_apply]

/-- A pure tensor annihilates the extended cokernel whenever its second
factor annihilates the original cokernel. -/
theorem mem_annihilator_cokernel_map (s : S) {f : L}
    (hf : f ∈ Module.annihilator L (P ⧸ range X)) :
    s ⊗ₜ[R] f ∈ Module.annihilator (S ⊗[R] L) ((S ⊗[R] P) ⧸ range (map S X)) := by
  rw [(cokernelMapEquiv (R := R) S X).annihilator_eq]
  exact tmul_mem_annihilator (R := R) s hf

section

variable {A M N : Type*} [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  {g : M →ₗ[A] N} {f : A}

/-- Scaled inversion commutes with extension of coefficients if the
kernel multiplier still kills the kernel after extension. -/
theorem scaledInverse_map_of_mem_annihilator {c : A}
    (hc : c ∈ Module.annihilator A (ker g))
    (hS : (1 : S) ⊗ₜ[R] c ∈ Module.annihilator (S ⊗[R] A) (ker (map (A := R) S g)))
    (hf : f ∈ Module.annihilator A (N ⧸ range g)) :
    (map (A := R) S g).scaledInverse hS (mem_annihilator_cokernel_map S 1 hf) =
      map (A := R) S (g.scaledInverse hc hf) := by
  apply hom_ext
  intro n
  obtain ⟨m, hm⟩ := Submodule.mem_annihilator_quotient_iff.mp hf n
  rw [map_tmul, g.scaledInverse_eq hc hf hm]
  have he : map (A := R) S g ((1 : S) ⊗ₜ[R] m) =
      ((1 : S) ⊗ₜ[R] f) • ((1 : S) ⊗ₜ[R] n) := by
    rw [map_tmul, hm, tmul_smul_tmul, one_mul]
  rw [scaledInverse_eq _ _ _ he, tmul_smul_tmul, one_mul]

/-- The scaled inverse commutes with any extension of coefficients
that preserves the injectivity of the given map. -/
theorem scaledInverse_map_of_injective (hg : Function.Injective g)
    (hS : Function.Injective (map (A := R) S g))
    (hf : f ∈ Module.annihilator A (N ⧸ range g)) :
    (map (A := R) S g).scaledInverse (c := 1)
      (by simp [ker_eq_bot.mpr hS, Module.mem_annihilator])
      (mem_annihilator_cokernel_map S 1 hf) =
      map (A := R) S (g.scaledInverse (c := 1)
        (by simp [ker_eq_bot.mpr hg, Module.mem_annihilator]) hf) := by
  have hk : (1 : A) ∈ Module.annihilator A (ker g) := by
    simp [ker_eq_bot.mpr hg, Module.mem_annihilator]
  have hk' : (1 : S) ⊗ₜ[R] (1 : A) ∈ Module.annihilator (S ⊗[R] A)
      (ker (map (A := R) S g)) := by
    simp [ker_eq_bot.mpr hS, Module.mem_annihilator]
  exact scaledInverse_map_of_mem_annihilator S hk hk' hf

/-- The scaled inverse of an injection with flat cokernel commutes with
arbitrary extension of coefficients. Neither module needs to be flat. -/
theorem scaledInverse_map [Module.Flat R (N ⧸ range g)] (hg : Function.Injective g)
    (hf : f ∈ Module.annihilator A (N ⧸ range g)) :
    (map (A := R) S g).scaledInverse (c := 1)
      (by simp [ker_eq_bot.mpr (map_injective_of_flat_cokernel (R := R) S hg),
        Module.mem_annihilator]) (mem_annihilator_cokernel_map S 1 hf) =
      map (A := R) S (g.scaledInverse (c := 1)
        (by simp [ker_eq_bot.mpr hg, Module.mem_annihilator]) hf) :=
  scaledInverse_map_of_injective S hg (map_injective_of_flat_cokernel (R := R) S hg) hf

end

end TauCeti.CentralBaseChange
