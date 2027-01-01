/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.Pairing
public import QPainleve.RingTheory.FittingIdeal.Kernel.Geometric
public import QPainleve.RingTheory.FittingIdeal.Kernel.Faithful
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Basic

/-! # Evaluation over the closed locus of a line of solutions

Given a system of linear equations and a bilinear action of the space of
unknowns, suppose that the geometric solution spaces have dimension at most
one and that all nonzero geometric solutions act by isomorphisms. The
zeroth Fitting ideal of the dual cokernel then cuts out a locus carrying an
isomorphism twisted by the solution line. If the target is faithful, joint
surjectivity alone detects this locus over every test algebra.
-/

public section

open Function Module TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (b.baseChange₂ K x))

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "L" => ker (d.baseChange S)
local notation "F" => TensorProduct.lift (LinearMap.comp (b.baseChange₂ S) (Submodule.subtype L))
local notation "I" => fittingIdeal R C 0

variable [Module.Finite S (S ⊗[R] V)] [Module.Finite S (S ⊗[R] W)]
    [Projective S (S ⊗[R] W)]

include hd hb

/-- The canonical evaluation identifies the source twisted by the solution
line with the target. No trivialization of the solution line is chosen. -/
theorem bijective_lift_ker_baseChange_of_fittingIdeal_le_ker
    (h : I ≤ RingHom.ker (algebraMap R S)) : Bijective (F) := by
  have := d.invertible_coker_dualMap_baseChange_of_geometric S hd h
  have := d.invertible_ker_baseChange_of_geometric S hd h
  rw [bijective_lift_ker_iff_forall_bijective_baseChange₂]
  intro K _ _ _ x hx hn
  let : Algebra R K := ((algebraMap S K).comp (algebraMap R S)).toAlgebra
  let : IsScalarTower R S K := .of_algebraMap_eq fun _ ↦ rfl
  rw [bijective_baseChange₂_baseChange₂_apply_iff]
  apply hb K
  · rw [mem_ker, baseChange_baseChange, comp_apply, comp_apply,
      LinearEquiv.coe_toLinearMap, map_eq_zero_iff _ (LinearEquiv.injective _)] at hx
    exact hx
  · exact (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr hn

variable [FaithfulSMul S (S ⊗[R] W)]

/-- Joint surjectivity detects the closed condition when the extended
target is faithful. In particular it detects the equations on nilpotents. -/
theorem surjective_lift_ker_baseChange_iff_fittingIdeal_le_ker :
    Surjective (F) ↔ I ≤ RingHom.ker (algebraMap R S) :=
  ⟨d.fittingIdeal_coker_dualMap_le_ker_of_surjective S S (F),
    fun h ↦ (d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h).2⟩

/-- On a faithful target, the same condition represents invertible evaluation. -/
theorem bijective_lift_ker_baseChange_iff_fittingIdeal_le_ker :
    Bijective (F) ↔ I ≤ RingHom.ker (algebraMap R S) :=
  ⟨fun h ↦ d.fittingIdeal_coker_dualMap_le_ker_of_surjective S S (F) h.2,
    d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb⟩

end LinearMap
