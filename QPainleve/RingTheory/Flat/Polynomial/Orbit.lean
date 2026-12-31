/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Localization
public import QPainleve.LinearAlgebra.End.LocallyFinite
import TauCeti.LinearAlgebra.Eigenspace.Transport

/-!
# Detecting relative projectivity inside a module with a coordinate operator

A fibrewise embedding lets one test for coordinate torsion in the ambient
space. This ambient space need only be a module over the base ring.
-/

public section

open Polynomial LinearMap TensorProduct

universe u

namespace Module

variable {R : Type u} {A U M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra R[X] A] [IsScalarTower R R[X] A] (S : Submonoid R[X]) [IsLocalization S A]
    [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]
    [AddCommGroup M] [Module R M]

include S in
/-- A finitely presented module on a localized affine line, embedded on
geometric fibres into a module with an intertwining operator, is projective
precisely when it is base flat and each image misses the locally finite part. -/
theorem projective_iff_disjoint_locallyFiniteSubmodule [FinitePresentation A U]
    (f : U →ₗ[R] M) (D : End R M)
    (he : ∀ x, D (f x) = f (algebraMap R[X] A X • x))
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (f.baseChange K)) :
    Projective A U ↔ Flat R U ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Disjoint (LinearMap.range (f.baseChange K))
        (End.locallyFiniteSubmodule (D.baseChange K)) := by
  rw [projective_localization_polynomial_iff S]
  refine and_congr_right fun _ ↦ ?_
  let T := Algebra.lsmul R R U (algebraMap R[X] A X)
  have hc : D ∘ₗ f = f ∘ₗ T := LinearMap.ext he
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ ?_
  have hd : D.baseChange K ∘ₗ f.baseChange K = f.baseChange K ∘ₗ T.baseChange K := by
    rw [← baseChange_comp, hc, baseChange_comp]
  have hi : Set.MapsTo (D.baseChange K) (LinearMap.range (f.baseChange K))
      (LinearMap.range (f.baseChange K)) :=
    Function.Semiconj.mapsTo_range (LinearMap.congr_fun hd.symm)
  have hmem (c : K) (x : K ⊗[R] U) :
      T.baseChange K x = c • x ↔ f.baseChange K x ∈ End.eigenspace (D.baseChange K) c := by
    have hspace : End.eigenspace (T.baseChange K) c =
        (End.eigenspace (D.baseChange K) c).comap (f.baseChange K) :=
      TauCeti.genEigenspace_eq_comap_of_intertwine (hf K) (LinearMap.congr_fun hd.symm) c 1
    rw [← End.mem_eigenspace_iff, hspace, Submodule.mem_comap]
  rw [disjoint_iff, ← not_ne_iff, End.inf_locallyFiniteSubmodule_ne_bot_iff hi]
  constructor
  · rintro h ⟨c, _, ⟨x, rfl⟩, hx⟩
    exact (map_ne_zero_iff (f.baseChange K) (hf K)).mp hx.2 (h c x ((hmem c x).mpr hx.1))
  · intro h c x hx
    by_contra hne
    exact h ⟨c, f.baseChange K x, mem_range_self _ _, (hmem c x).mp hx,
      (map_ne_zero_iff (f.baseChange K) (hf K)).mpr hne⟩

end Module
