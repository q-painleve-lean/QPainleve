/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Bilinear
public import Mathlib.RingTheory.PicardGroup
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Line
import QPainleve.RingTheory.PicardGroup.Generator
import QPainleve.LinearAlgebra.Span.Generator
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.BaseChange

/-! # Evaluation at a generator of a free line -/

public section

open Function TensorProduct

namespace LinearMap

variable {R L V W : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (b : L →ₗ[R] V →ₗ[R] W)

/-- A single surjective evaluation implies joint surjectivity. -/
theorem surjective_lift_of_surjective_apply {x : L} (h : Surjective (b x)) :
    Surjective (TensorProduct.lift b) := by
  intro w
  obtain ⟨v, rfl⟩ := h w
  exact ⟨x ⊗ₜ[R] v, rfl⟩

/-- When the parameter line is free, a bijective linearization yields an
actual parameter giving an isomorphism. -/
theorem exists_bijective_apply_of_bijective_lift [Module.Invertible R L] [Module.Free R L]
    (h : Bijective (TensorProduct.lift b)) : ∃ x : L, Bijective (b x) := by
  obtain ⟨x, hx⟩ := Module.Invertible.free_iff_exists_span_singleton_eq_top.mp
    (inferInstance : Module.Free R L)
  exact ⟨x, (b.bijective_lift_iff_of_bijective_toSpanSingleton
    (LinearMap.bijective_toSpanSingleton_iff.mpr hx)).mp h⟩

/-- A bijective linearization with invertible parameter module can be
evaluated at a single parameter on each member of a finite principal cover. -/
theorem exists_finset_bijective_baseChange₂_apply [Module.Invertible R L]
    (h : Bijective (TensorProduct.lift b)) :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ r ∈ s, ∃ x, Bijective (b.baseChange₂ (Localization.Away r) x) := by
  obtain ⟨s, hs, hL⟩ := Module.Invertible.exists_finset_free_localization R L
  refine ⟨s, hs, fun r hr ↦ ?_⟩
  let S := Localization.Away r
  have := hL r hr
  have hφ := IsLocalizedModule.isBaseChange (.powers r) S
    (LocalizedModule.mkLinearMap (.powers r) L)
  have := Module.Free.of_equiv hφ.equiv.symm
  apply exists_bijective_apply_of_bijective_lift
  rw [bijective_lift_baseChange₂_iff]
  exact (LinearEquiv.baseChange R S _ _ (LinearEquiv.ofBijective _ h)).bijective

end LinearMap
