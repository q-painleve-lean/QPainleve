/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Colimit.Module.Iterate
public import Mathlib.Algebra.Module.LocalizedModule.Away
import TauCeti.LinearAlgebra.End.Basic

/-!
# Recognizing localization over a parameter algebra

We can forget the action of the parameter algebra when forming iterate
colimits. Only the linear endomorphisms acting by the given element
and the underlying linear map are needed.
-/

public section

open Module.End Module.End.IterateColimit

namespace IsLocalizedModule.Away

variable {A R M N : Type*} [CommSemiring A] [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module A N] [Module R M] [Module R N]
    (s : A) (g : M →ₗ[A] N)
    (T : Module.End R M) (S : Module.End R N) (f : M →ₗ[R] N)
    (hf : S ∘ₗ f = f ∘ₗ T)

/-- The target action must already be invertible. The comparison on
iterate colimits then detects the universal localization map. -/
theorem iff_bijective_and_map_bijective
    (hT : ∀ x, T x = s • x) (hS : ∀ y, S y = s • y) (he : ∀ x, f x = g x) :
    IsLocalizedModule.Away s g ↔ Function.Bijective S ∧
      Function.Bijective (IterateColimit.map T S f hf) := by
  have hu : IsUnit (algebraMap A (Module.End A N) s) ↔ Function.Bijective S := by
    rw [Module.End.isUnit_iff]
    exact iff_of_eq (congrArg Function.Bijective (funext fun y ↦
      (Module.algebraMap_end_apply A A N s y).trans (hS y).symm))
  rw [← hu, Function.Bijective, map_injective_iff, map_surjective_iff]
  simp only [Module.End.pow_apply_eq_pow_smul T hT, Module.End.pow_apply_eq_pow_smul S hS, he,
    LinearMap.mem_range]
  constructor
  · intro h
    refine ⟨isUnit_algebraMap g s, fun _ _ heq ↦ exists_of_eq s heq, fun y ↦ ?_⟩
    obtain ⟨k, x, hx⟩ := surj g s y
    exact ⟨k, x, hx.symm⟩
  · rintro ⟨hu, hk, hs⟩
    refine IsLocalizedModule.Away.mk hu (fun y ↦ ?_) hk
    obtain ⟨k, x, hx⟩ := hs y
    exact ⟨k, x, hx.symm⟩

end IsLocalizedModule.Away
