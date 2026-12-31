/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Submodule
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Equality of stages from a single evaluation on each closed fibre -/

public section

open Function Module Submodule TensorProduct TensorProduct.AlgebraTensorModule

universe u

namespace LinearMap

variable {S : Type u} [CommRing S] {M V W : Type*} [AddCommMonoid M] [Module S M]
    [AddCommMonoid V] [Module S V] [AddCommGroup W] [Module S W]
    (b : M →ₗ[S] V →ₗ[S] W) (P : Submodule S V) (Q : Submodule S W)
    [Module.Finite S Q]
    (hi : ∀ (m : Ideal S) [m.IsMaximal], Injective (Q.subtype.lTensor m.ResidueField))

include hi in
/-- An inclusion of the joint image is an equality if in each geometric
closed fibre one parameter acts injectively on the source stage and the
target stage has no greater dimension. The parameter need not lift. -/
theorem map₂_eq_of_exists_of_le (A : Submodule S M)
    (hb : ∀ (m : Ideal S) [m.IsMaximal] (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra S K] [Algebra m.ResidueField K] [IsScalarTower S m.ResidueField K],
      ∃ x ∈ A.baseChange K,
        Injective ((b.baseChange₂ K x).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    (hle : map₂ b A P ≤ Q) :
    map₂ b A P = Q := by
  refine eq_of_le_of_baseChange_eq_geometric hle hi ?_
  intro m _ K _ _ _ _ _
  have hle' := baseChange_mono K hle
  rw [Submodule.baseChange_map₂] at hle' ⊢
  have : Module.Finite K (Q.baseChange K) := Module.Finite.range _
  obtain ⟨x, hx, hinj, hr⟩ := hb m K
  have hm : (P.baseChange K).map (b.baseChange₂ K x) ≤
      map₂ (b.baseChange₂ K) (A.baseChange K) (P.baseChange K) := by
    rw [← map₂_span_singleton_eq_map]
    exact map₂_le_map₂_left ((span_singleton_le_iff_mem _ _).mpr hx)
  refine le_antisymm hle' (le_trans ?_ hm)
  refine (Submodule.eq_of_le_of_finrank_le (hm.trans hle') ?_).ge
  rwa [← range_domRestrict, finrank_range_of_inj hinj]

include hi in
/-- An inclusion for one parameter is an equality if its nonzero geometric
specializations satisfy the stage test and a separate evaluation is
surjective with nonzero closed fibres. -/
theorem map_eq_of_surjective_eval_of_le
    {x : M} {X Y : Type*} [AddCommMonoid X] [Module S X] [AddCommGroup Y] [Module S Y]
    (a : M →ₗ[S] X →ₗ[S] Y) (hs : Surjective (a x))
    (hY : ∀ (m : Ideal S) [m.IsMaximal], Nontrivial (m.ResidueField ⊗[S] Y))
    (hb : ∀ (m : Ideal S) [m.IsMaximal] (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra S K] [Algebra m.ResidueField K] [IsScalarTower S m.ResidueField K],
      let y := (1 : K) ⊗ₜ[S] x
      y ≠ 0 →
        Injective ((b.baseChange₂ K y).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    (hle : P.map (b x) ≤ Q) : P.map (b x) = Q := by
  rw [← map₂_span_singleton_eq_map] at hle ⊢
  refine map₂_eq_of_exists_of_le b P Q hi _ ?_ hle
  intro m _ K _ _ _ _ _
  refine ⟨_, tmul_mem_baseChange_of_mem (1 : K) (mem_span_singleton_self x), hb m K ?_⟩
  have : Nontrivial (K ⊗[S] Y) := by
    have : Nontrivial (K ⊗[m.ResidueField] (m.ResidueField ⊗[S] Y)) :=
      (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right m.ResidueField K).mpr (hY m)
    exact (cancelBaseChange S m.ResidueField K K Y).injective.nontrivial
  intro hz
  apply ne_zero_of_surjective (baseChange_surjective K hs)
  have he := congrArg (a.baseChange₂ K) hz
  rwa [baseChange₂_tmul, one_smul, map_zero] at he

end LinearMap
