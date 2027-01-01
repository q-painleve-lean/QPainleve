/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic

/-! # Torsion of quotients under extension and contraction of submodules -/

public section

open Submodule

namespace LinearMap

/-- Contraction preserves torsion of the quotient for the original submonoid. -/
theorem isTorsion'_quotient_comap {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {Q : Submodule S N} {T : Submonoid R} (f : M →ₗ[R] N)
    (ht : Module.IsTorsion' (N ⧸ Q) (Algebra.algebraMapSubmonoid S T)) :
    Module.IsTorsion' (M ⧸ (Q.restrictScalars R).comap f) T := by
  refine (isTorsion'_quotient_iff _ _).mpr fun x ↦ ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ := (isTorsion'_quotient_iff _ _).mp ht (f x)
  refine ⟨z, hz, ?_⟩
  change f (z • x) ∈ Q
  rwa [map_smul, ← IsScalarTower.algebraMap_smul S]

/-- Extension along a spanning map preserves torsion of the quotient. -/
theorem isTorsion'_quotient_span_image {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {P : Submodule R M} (f : M →ₗ[R] N)
    (hspan : span S (Set.range f) = ⊤) {T : Submonoid R}
    (ht : Module.IsTorsion' (M ⧸ P) T) :
    Module.IsTorsion' (N ⧸ span S (f '' P)) (Algebra.algebraMapSubmonoid S T) := by
  refine (Submodule.isTorsion'_quotient_iff _ _).mpr fun y ↦ ?_
  have hy : y ∈ span S (Set.range f) := by rw [hspan]; exact mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨r, hr, h⟩ := (Submodule.isTorsion'_quotient_iff _ _).mp ht x
    refine ⟨algebraMap R S r, ⟨r, hr, rfl⟩, ?_⟩
    rw [IsScalarTower.algebraMap_smul, ← map_smul]
    exact subset_span ⟨_, h, rfl⟩
  | zero => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    refine ⟨r * s, mul_mem hr hs, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm r s x]
    exact (span S _).add_mem ((span S _).smul_mem _ hx) ((span S _).smul_mem _ hy)
  | smul a x _ hx =>
    obtain ⟨r, hr, hx⟩ := hx
    refine ⟨r, hr, ?_⟩
    rw [smul_comm]
    exact (span S _).smul_mem _ hx

end LinearMap
