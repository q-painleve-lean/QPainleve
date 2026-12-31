/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Localization
public import QPainleve.LinearAlgebra.End.LocallyFinite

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
      (LinearMap.range (f.baseChange K)) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, DFunLike.congr_fun hd.symm x⟩
  rw [disjoint_iff, ← not_ne_iff, End.inf_locallyFiniteSubmodule_ne_bot_iff hi]
  constructor
  · rintro h ⟨c, _, ⟨x, rfl⟩, hx⟩
    have hz : x = 0 := h c x <| hf K (by
      rw [← comp_apply, ← hd, comp_apply, hx.apply_eq_smul, map_smul])
    exact hx.2 (by rw [hz, map_zero])
  · intro h c x hx
    by_contra hne
    refine h ⟨c, f.baseChange K x, mem_range_self _ _, End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · change T.baseChange K x = _ at hx
      rw [← comp_apply, hd, comp_apply, hx, map_smul]
    · exact fun hz ↦ hne (hf K (hz.trans (map_zero _).symm))

end Module
