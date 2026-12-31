/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-! # Generators of a faithful cyclic module -/

public section

open Function LinearMap Submodule

variable {R L : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L] [FaithfulSMul R L]

/-- Every generator of a faithful module gives a trivialization. -/
theorem LinearMap.bijective_toSpanSingleton_iff {x : L} :
    Bijective (toSpanSingleton R L x) ↔ span R {x} = ⊤ := by
  refine ⟨fun h ↦ by rw [← range_toSpanSingleton, range_eq_top.mpr h.surjective],
    fun h ↦ ⟨?_, by rw [← range_eq_top, range_toSpanSingleton, h]⟩⟩
  intro r s he
  have : FaithfulSMul R (Module.End R L) := FaithfulSMul.tower_bot R (Module.End R L) L
  apply FaithfulSMul.algebraMap_injective R (Module.End R L)
  exact LinearMap.ext_on h (Set.eqOn_singleton.mpr he)

/-- There is a unique unit taking one generator of a faithful module to another. -/
theorem Submodule.existsUnique_units_smul_eq_of_span_singleton_eq_top {x y : L}
    (hx : span R {x} = ⊤) (hy : span R {y} = ⊤) : ∃! u : Rˣ, u • x = y := by
  have hb := bijective_toSpanSingleton_iff.mpr hx
  let e := (LinearEquiv.ofBijective _ hb).symm
  obtain ⟨u, hu⟩ := e.exists_units_smul_eq_of_span_singleton_eq_top hx hy
  exact ⟨u, hu, fun v hv ↦ Units.ext (hb.injective (hv.trans hu.symm))⟩
