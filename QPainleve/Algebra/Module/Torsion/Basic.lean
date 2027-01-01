/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Submodule.Saturation

/-! # Torsion of quotients under extension and contraction of submodules -/

public section

open Submodule

namespace LinearMap

/-- Contraction preserves torsion of the quotient for the original submonoid. -/
theorem isTorsion'_quotient_comap {R S M N : Type*} [Ring R] [Ring S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {Q : Submodule S N} {T : Submonoid R} (f : M →ₛₗ[σ] N)
    (ht : Module.IsTorsion' (N ⧸ Q) (T.map σ)) :
    Module.IsTorsion' (M ⧸ Q.comap f) T := fun q ↦ by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨⟨_, ⟨z, hz, rfl⟩⟩, hn⟩ := @ht (Submodule.Quotient.mk (f x))
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [Submonoid.smul_def] at hn ⊢
  dsimp only at hn ⊢
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hn ⊢
  change f (z • x) ∈ Q
  rwa [map_smulₛₗ]

/-- Extension along a spanning semilinear map preserves torsion of the quotient. -/
theorem isTorsion'_quotient_span_image {R S M N : Type*} [Ring R] [CommRing S] {σ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {P : Submodule R M} (f : M →ₛₗ[σ] N)
    (hspan : span S (Set.range f) = ⊤) {T : Submonoid R}
    (ht : Module.IsTorsion' (M ⧸ P) T) :
    Module.IsTorsion' (N ⧸ span S (f '' P)) (T.map σ) := by
  have hs : span S (Set.range f) ≤ saturation (T.map σ) (span S (f '' P)) := by
    refine span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨⟨r, hr⟩, h⟩ := @ht (Submodule.Quotient.mk x)
    rw [Submonoid.smul_def] at h
    dsimp only at h
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
    refine mem_saturation_iff.mpr ⟨σ r, ⟨r, hr, rfl⟩, ?_⟩
    rw [← map_smulₛₗ]
    exact subset_span ⟨_, h, rfl⟩
  rw [hspan] at hs
  exact (isTorsion'_quotient_iff _ _).mpr fun _ ↦ mem_saturation_iff.mp (hs mem_top)

end LinearMap
