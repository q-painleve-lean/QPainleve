/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Geometric
public import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Equality of stages from a single evaluation on each closed fibre -/

public section

open Function Module Submodule TensorProduct TensorProduct.AlgebraTensorModule

universe u

namespace LinearMap

variable {R M V W : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W]
    (S : Type u) [CommRing S] [Algebra R S]
    (b : M →ₗ[R] V →ₗ[R] W) (P : Submodule R V) (Q : Submodule R W)
    [Module.Finite S (Q.baseChange S)]
    (hi : ∀ (m : Ideal S) [m.IsMaximal],
      Injective ((Q.baseChange S).subtype.lTensor m.ResidueField))

include hi in
/-- An inclusion of the joint image is an equality if in each geometric
closed fibre one parameter acts injectively on the source stage and the
target stage has no greater dimension. The parameter need not lift. -/
theorem map₂_baseChange_eq_of_le_of_exists (A : Submodule S (S ⊗[R] M))
    (hb : ∀ (m : Ideal S) [m.IsMaximal] (K : Type u) [Field K] [IsAlgClosed K]
      [Algebra R K] [Algebra S K] [IsScalarTower R S K]
      [Algebra m.ResidueField K] [IsScalarTower S m.ResidueField K],
      ∃ x ∈ (A.baseChange K).map (cancelBaseChange R S K K M).toLinearMap,
        Injective ((b.baseChange₂ K x).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    (hle : map₂ (b.baseChange₂ S) A (P.baseChange S) ≤ Q.baseChange S) :
    map₂ (b.baseChange₂ S) A (P.baseChange S) = Q.baseChange S := by
  refine eq_of_le_of_baseChange_eq_geometric hle hi ?_
  intro m _ K _ _ _ _ _
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  let e := cancelBaseChange R S K K W
  have he := map_cancelBaseChange_baseChange_baseChange (K := S) Q K
  have hle' := Submodule.map_mono (f := e.toLinearMap) (baseChange_mono K hle)
  apply map_injective_of_injective (f := e.toLinearMap) e.injective
  rw [Submodule.baseChange_map₂, map_cancelBaseChange_map₂,
    map_cancelBaseChange_baseChange_baseChange, he] at hle' ⊢
  have : Module.Finite K ((Q.baseChange S).baseChange K) := Module.Finite.range _
  have : Module.Finite K (Q.baseChange K) :=
    Module.Finite.equiv (e.ofSubmodules _ _ he)
  obtain ⟨x, hx, hinj, hr⟩ := hb m K
  have hm : (P.baseChange K).map (b.baseChange₂ K x) ≤
      map₂ (b.baseChange₂ K) ((A.baseChange K).map (cancelBaseChange R S K K M).toLinearMap)
        (P.baseChange K) := by
    rw [← map₂_span_singleton_eq_map]
    exact map₂_le_map₂_left ((span_singleton_le_iff_mem _ _).mpr hx)
  refine le_antisymm hle' (le_trans ?_ hm)
  refine (Submodule.eq_of_le_of_finrank_le (hm.trans hle') ?_).ge
  rwa [← range_domRestrict, finrank_range_of_inj hinj]

include hi in
/-- One solution matching the stages by inclusion suffices when a separate
evaluation is surjective with nonzero closed fibres. Only that solution
needs the geometric test. No bound on kernel dimension is required. -/
theorem map_baseChange₂_eq_of_surjective_eval_of_le
    {N X Y : Type*} [AddCommMonoid N] [Module R N] (d : M →ₗ[R] N)
    {x : S ⊗[R] M} (hx : x ∈ ker (d.baseChange S))
    [AddCommMonoid X] [Module S X] [AddCommGroup Y] [Module S Y]
    (a : S ⊗[R] M →ₗ[S] X →ₗ[S] Y) (hs : Surjective (a x))
    (hY : ∀ (m : Ideal S) [m.IsMaximal], Nontrivial (m.ResidueField ⊗[S] Y))
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], let y := (IsScalarTower.toAlgHom R S K).toLinearMap.rTensor M x
      y ∈ ker (d.baseChange K) → y ≠ 0 →
        Injective ((b.baseChange₂ K y).domRestrict (P.baseChange K)) ∧
        finrank K (Q.baseChange K) ≤ finrank K (P.baseChange K))
    (hle : (P.baseChange S).map (b.baseChange₂ S x) ≤ Q.baseChange S) :
    (P.baseChange S).map (b.baseChange₂ S x) = Q.baseChange S := by
  rw [← map₂_span_singleton_eq_map] at hle ⊢
  refine map₂_baseChange_eq_of_le_of_exists S b P Q hi _ ?_ hle
  intro m _ K _ _ _ _ _ _ _
  rw [map_cancelBaseChange_baseChange]
  refine ⟨_, subset_span (Set.mem_image_of_mem _ (mem_span_singleton_self x)), hb K ?_ ?_⟩
  · rw [mem_ker, ← rTensor_baseChange, mem_ker.mp hx, map_zero]
  · have : Nontrivial (K ⊗[S] Y) := by
      have : Nontrivial (K ⊗[m.ResidueField] (m.ResidueField ⊗[S] Y)) :=
        (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right m.ResidueField K).mpr (hY m)
      exact (cancelBaseChange S m.ResidueField K K Y).injective.nontrivial
    intro hy
    have hz : (1 : K) ⊗ₜ[S] x = 0 := by
      apply (cancelBaseChange R S K K M).injective
      rw [cancelBaseChange_tmul_eq_smul_rTensor, hy, smul_zero, map_zero]
    apply ne_zero_of_surjective (baseChange_surjective K hs)
    have he := congrArg (a.baseChange₂ K) hz
    rwa [baseChange₂_tmul, one_smul, map_zero] at he

end LinearMap
