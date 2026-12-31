/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Strict
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.LinearAlgebra.Span.Basic

/-! # Testing equality of flags on bounded quotients

The bounds for the zero tests can be chosen independently of the
overmodules used to compare colengths. In particular a uniform pole
bound can be used for a family even if the comparison of colengths is
available only after specialization.
-/

public section

open Module

namespace Submodule.IsScalarFlag

variable {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M} {T' : Module.End S N} {c' : Fin n → S}
    {Q' P' : Submodule S N} {G : Fin (n + 1) → Submodule S N}

/-- Compare the top lattices inside a spanning pair of overmodules, with
source colength at most target colength. Then vanishing of the maps from
each stage modulo a lower bound to the pole bound modulo the corresponding
target stage detects equality of the flags after taking scalar spans.
The lower bound and pole bound may depend on the stage. -/
theorem forall_mapₛₗ_eq_zero_iff_span_image_eq
    (H : IsScalarFlag T c d Q P F) (H' : IsScalarFlag T' c' d Q' P' G)
    {σ : R →+* S} {f : M →ₛₗ[σ] N}
    {A : Fin (n + 1) → Submodule R M} {B : Fin (n + 1) → Submodule S N}
    (hu : ∀ i, F i ≤ (B i).comap f) (hl : ∀ i, A i ≤ (G i).comap f)
    {U : Submodule R M} {V : Submodule S N}
    [Module.Finite R (U.Subquotient P)] [Module.Flat R (U.Subquotient P)]
    [Module.Flat S (V.Subquotient P')]
    (hv : P' ≤ V) (hs : span S (f '' U) = V)
    (hr : ∀ (m : Ideal S) [m.IsMaximal],
      rankAtStalk (U.Subquotient P) (PrimeSpectrum.comap σ ⟨m, inferInstance⟩) ≤
        rankAtStalk (V.Subquotient P') ⟨m, inferInstance⟩) :
    (∀ i, Subquotient.mapₛₗ f (hu i) (hl i) = 0) ↔ ∀ i, span S (f '' F i) = G i := by
  have he (i) : Subquotient.mapₛₗ f (hu i) (hl i) = 0 ↔ span S (f '' F i) ≤ G i := by
    rw [Subquotient.mapₛₗ_eq_zero_iff, span_image_le_iff]
    rfl
  simp_rw [he]
  refine ⟨fun h ↦ ?_, fun h i ↦ (h i).le⟩
  let : Algebra R S := σ.toAlgebra
  let := Module.compHom N σ
  have := IsScalarTower.of_compHom R S N
  let g := f.toLinearMapOfCompHom (fun _ _ ↦ rfl)
  have hg : ⇑g = f := LinearMap.coe_toLinearMapOfCompHom ..
  rw [← hg] at h hs ⊢
  have hp : span S (g '' P) ≤ P' := by
    rw [← H.last, ← H'.last]
    exact h _
  have he := ((rankAtStalk_subquotient_le_iff_of_span_image_eq (f := g) hs hp).mp hr).1
  rw [inf_eq_right.mpr hv] at he
  exact (H.span_image_eq_and_isBaseChange H' (le_antisymm hp he) h).1

end Submodule.IsScalarFlag
