/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Localizing a principal completion

The image of the completed module pulls back to the image of the
original module after inverting the parameter. No separatedness is
required. A submodule of the completion is recovered from its localized
image whenever it contains the kernel of localization.
-/

public section

open scoped Pointwise
open Submodule IsLocalizedModule

namespace AdicCompletion

variable {R U W V : Type*} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
    (r : R) (f : U →ₗ[R] W) [IsLocalizedModule.Away r f]
    (g : AdicCompletion (Ideal.span {r}) U →ₗ[R] V) [IsLocalizedModule.Away r g]

local notation "I" => Ideal.span (singleton r : Set R)
local notation "j" => IsLocalizedModule.map (Submonoid.powers r) f g (of I U)

/-- The preimage of the completed lattice is precisely the original
image, including in the presence of parameter torsion. -/
theorem comap_range_localizedMap_of :
    (LinearMap.range g).comap j = LinearMap.range f := by
  ext x
  rw [mem_comap]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨n, u, hu⟩ := IsLocalizedModule.Away.surj f r x
    have e : g (r ^ n • y) = g (of I U u) := by
      rw [map_smul, hy, ← map_smul, hu, IsLocalizedModule.map_apply]
    obtain ⟨l, hl⟩ := IsLocalizedModule.Away.exists_of_eq r e
    have h : r ^ l • u ∈ I ^ (l + n) • (⊤ : Submodule R U) := by
      rw [← of_mem_pow_smul_top_iff, map_smul, ← hl, ← mul_smul, ← pow_add,
        Ideal.span_singleton_pow, ideal_span_singleton_smul]
      exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, mem_top, rfl⟩
    rw [Ideal.span_singleton_pow, ideal_span_singleton_smul] at h
    obtain ⟨v, _, hv⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp h
    refine ⟨v, IsLocalizedModule.smul_injective f
      (⟨_, ⟨l + n, rfl⟩⟩ : Submonoid.powers r) ?_⟩
    change r ^ (l + n) • f v = r ^ (l + n) • x
    rw [← map_smul, hv, map_smul, pow_add, mul_smul, hu]
  · rintro ⟨u, rfl⟩
    rw [IsLocalizedModule.map_apply]
    exact LinearMap.mem_range_self _ _

/-- The pullback of the localized image of a submodule can be computed
before inverting the parameter if the submodule contains the localization kernel. -/
theorem comap_map_localizedMap_of (Q : Submodule R (AdicCompletion I U))
    (hQ : LinearMap.ker g ≤ Q) :
    (Q.map g).comap j = (Q.comap (of I U)).map f := by
  have h : (Q.map g).comap j ≤ LinearMap.range f :=
    (comap_mono (LinearMap.map_le_range (p := Q))).trans (comap_range_localizedMap_of r f g).le
  rw [← Submodule.map_comap_eq_of_le h, ← Submodule.comap_comp, IsLocalizedModule.map_comp,
    Submodule.comap_comp, Submodule.comap_map_eq_self hQ]

/-- If the completion embeds in its localization, the kernel of the expanded
map is the image of the non-separated part of the original module. -/
theorem ker_localizedMap_of (hg : Function.Injective g) :
    LinearMap.ker j = (⨅ n : ℕ, I ^ n • (⊤ : Submodule R U)).map f := by
  simpa only [Submodule.map_bot, comap_bot, ker_of] using
    comap_map_localizedMap_of r f g ⊥ (LinearMap.ker_eq_bot.mpr hg).le

end AdicCompletion
