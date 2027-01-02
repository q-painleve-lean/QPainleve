/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.Algebra.Module.LocalizedModule.ChangeSource

/-! # Restricting the source of a localization -/

public section

namespace IsLocalizedModule

variable {R M N V : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid V] [Module R V]
    (S : Submonoid R) (g : N →ₗ[R] V) [IsLocalizedModule S g]
    {f : M →ₗ[R] N} (hf : Function.Injective f)

include hf

/-- Precomposition with an injection still exhibits the localization
exactly when every element can be brought into its image by a denominator. -/
theorem comp_iff_forall_exists_smul_mem_range :
    IsLocalizedModule S (g.comp f) ↔ ∀ y, ∃ s : S, s • y ∈ LinearMap.range f := by
  constructor
  · intro h
    apply exists_smul_mem_range_of_map_surjective S (g.comp f) g
    rw [map_eq_id_of_comp_eq _ _ _ rfl]
    exact Function.surjective_id
  · intro h
    refine (comp_iff_bijective_localizedMap S f g).mpr
      ⟨LocalizedModule.map_injective S f hf, ?_⟩
    intro z
    induction z using LocalizedModule.induction_on with
    | _ y s =>
      obtain ⟨t, x, hx⟩ := h y
      exact ⟨LocalizedModule.mk x (t * s), by
        rw [LocalizedModule.map_mk, hx, LocalizedModule.mk_cancel_common_left]⟩

end IsLocalizedModule
