/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.ChangeSource
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-! # Restricting the source of a localization -/

public section

namespace IsLocalizedModule

variable {R M N V : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    (S : Submonoid R) (g : N →ₗ[R] V) [IsLocalizedModule S g]
    {f : M →ₗ[R] N} (hf : Function.Injective (LocalizedModule.map S f))

include hf

/-- If a map becomes injective after localization, precomposition preserves
the localization exactly when every element has a denominator multiple in its image. -/
theorem comp_iff_forall_exists_smul_mem_range :
    IsLocalizedModule S (g.comp f) ↔ ∀ y, ∃ s : S, s • y ∈ LinearMap.range f := by
  constructor
  · intro h
    apply exists_smul_mem_range_of_map_surjective S (g.comp f) g
    rw [map_eq_id_of_comp_eq _ _ _ rfl]
    exact Function.surjective_id
  · intro h
    refine (comp_iff_bijective_localizedMap S f g).mpr ⟨hf, ?_⟩
    let j := LocalizedModule.mkLinearMap S N
    rw [← map_surjective_iff_localizedModuleMap_surjective (LocalizedModule.mkLinearMap S M) j,
      ← LinearMap.range_eq_top, LinearMap.range_localizedMap_eq_localized₀_range]
    refine top_unique fun y _ ↦ ?_
    obtain ⟨⟨x, s⟩, rfl⟩ := mk'_surjective S j y
    exact (Submodule.mk'_mem_localized₀_iff _ S j x s).mpr (h x)

end IsLocalizedModule
