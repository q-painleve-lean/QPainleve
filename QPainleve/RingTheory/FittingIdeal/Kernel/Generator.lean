/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Uniqueness
import QPainleve.RingTheory.FittingIdeal.Kernel.Surjective
import QPainleve.RingTheory.PicardGroup.Generator
import QPainleve.LinearAlgebra.Span.Generator
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Generator
import QPainleve.LinearAlgebra.TensorProduct.Bilinear.Line
import TauCeti.Algebra.Module.Submodule.Map

/-! # Isomorphisms and generators of the solution line

Over an algebra on the closed solution locus, the joint evaluation is an
isomorphism. A single solution gives an isomorphism precisely when it
generates the line. In particular the obstruction to a global choice of
isomorphism on this locus is the class of the solution line.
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
local notation "Sol" => ker (d.baseChange S)
local notation "B" => LinearMap.comp (b.baseChange₂ S) (Submodule.subtype Sol)
local notation "I" => fittingIdeal R C 0

variable [Module.Finite S (S ⊗[R] V)] [Module.Finite S (S ⊗[R] W)]
    [Projective S (S ⊗[R] W)] [FaithfulSMul S (S ⊗[R] W)]

include hd hb

/-- A solution acting surjectively must generate the whole kernel. -/
theorem span_singleton_eq_top_of_surjective_baseChange₂_apply (x : Sol)
    (hx : Surjective (b.baseChange₂ S x.val)) : Submodule.span S {x} = ⊤ := by
  apply Submodule.map_injective_of_injective (Sol).subtype_injective
  rw [Submodule.map_span_singleton, Submodule.map_subtype_top]
  refine d.eq_ker_baseChange_of_surjective_lift b S hd hb
    ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property) ?_
  exact surjective_lift_of_surjective_apply _
    (x := ⟨x.val, Submodule.mem_span_singleton_self _⟩) hx

omit [FaithfulSMul S (S ⊗[R] W)] in
/-- Each generator on the closed locus gives an isomorphism. -/
theorem bijective_baseChange₂_apply_of_span_singleton_eq_top
    (h : I ≤ RingHom.ker (algebraMap R S)) (x : Sol) (hx : Submodule.span S {x} = ⊤) :
    Bijective (b.baseChange₂ S x.val) := by
  have := d.invertible_ker_baseChange_of_geometric S hd h
  exact ((B).bijective_lift_iff_of_bijective_toSpanSingleton
    (LinearMap.bijective_toSpanSingleton_iff.mpr hx)).mp
      (d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h)

/-- A surjective solution detects the equations of the closed locus and
generates the solution line there. -/
theorem surjective_baseChange₂_apply_iff (x : Sol) :
    Surjective (b.baseChange₂ S x.val) ↔
      I ≤ RingHom.ker (algebraMap R S) ∧ Submodule.span S {x} = ⊤ := by
  refine ⟨fun hx ↦ ⟨?_, d.span_singleton_eq_top_of_surjective_baseChange₂_apply b S hd hb x hx⟩,
    fun ⟨h, hx⟩ ↦ (d.bijective_baseChange₂_apply_of_span_singleton_eq_top b S hd hb h x hx).2⟩
  exact d.fittingIdeal_coker_dualMap_le_ker_of_surjective_apply S S
    (b.baseChange₂ S) x.property hx

/-- A single surjective solution is already an isomorphism, including
over a nonreduced base. -/
theorem bijective_baseChange₂_apply_iff_surjective (x : Sol) :
    Bijective (b.baseChange₂ S x.val) ↔ Surjective (b.baseChange₂ S x.val) := by
  refine ⟨Bijective.surjective, fun hx ↦ ?_⟩
  obtain ⟨h, hx'⟩ := (d.surjective_baseChange₂_apply_iff b S hd hb x).mp hx
  exact d.bijective_baseChange₂_apply_of_span_singleton_eq_top b S hd hb h x hx'

/-- Two surjective solutions, in particular two isomorphisms, differ by
a unique scalar unit. -/
theorem existsUnique_units_smul_eq_of_surjective_baseChange₂_apply (x y : Sol)
    (hx : Surjective (b.baseChange₂ S x.val)) (hy : Surjective (b.baseChange₂ S y.val)) :
    ∃! u : Sˣ, u • x = y := by
  obtain ⟨h, hx'⟩ := (d.surjective_baseChange₂_apply_iff b S hd hb x).mp hx
  have := d.invertible_ker_baseChange_of_geometric S hd h
  exact Submodule.existsUnique_units_smul_eq_of_span_singleton_eq_top hx'
    (d.span_singleton_eq_top_of_surjective_baseChange₂_apply b S hd hb y hy)

/-- On an affine test, the Fitting condition and freeness of the solution
line together characterize the existence of an isomorphism. -/
theorem exists_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker_and_free :
    (∃ x ∈ Sol, Bijective (b.baseChange₂ S x)) ↔
      I ≤ RingHom.ker (algebraMap R S) ∧ Free S ↥Sol := by
  constructor
  · rintro ⟨x, hx, hx'⟩
    obtain ⟨h, hg⟩ := (d.surjective_baseChange₂_apply_iff b S hd hb ⟨x, hx⟩).mp hx'.2
    have := d.invertible_ker_baseChange_of_geometric S hd h
    exact ⟨h, Module.Invertible.free_iff_exists_span_singleton_eq_top.mpr ⟨_, hg⟩⟩
  · rintro ⟨h, _⟩
    have := d.invertible_ker_baseChange_of_geometric S hd h
    obtain ⟨x, hx⟩ := (B).exists_bijective_apply_of_bijective_lift
      (d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h)
    exact ⟨x.val, x.property, hx⟩

end LinearMap
