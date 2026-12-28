/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.Noetherian.Basic
public import QPainleve.Algebra.Module.Submodule.Pointwise.Intertwine
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Exact

/-!
# Restriction and projection of a subquotient

For the intersection with the kernel and the image of a linear map,
the successive quotients form a short exact sequence. No surjectivity
on the ambient module is required.
-/

public section

open LinearMap Module

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} (f : M →ₗ[R] N)

/-- The kernel and image filtrations recover the original layer by extension. -/
theorem shortExact_inf_ker_map (h : Q ≤ P) :
    let i := map (p := P ⊓ ker f) (q := Q ⊓ ker f) (p' := P) (q' := Q)
      LinearMap.id inf_le_left inf_le_left
    let π := map (p := P) (q := Q) (p' := P.map f) (q' := Q.map f)
      f (le_comap_map ..) (le_comap_map ..)
    Function.Exact i π ∧ Function.Injective i ∧ Function.Surjective π := by
  refine ⟨?_, (map_injective_iff ..).mpr (le_inf inf_le_right (inf_le_of_left_le inf_le_right)),
    (map_surjective_iff ..).mpr le_sup_left⟩
  intro z
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  rw [map_mk, mk_eq_zero_iff]
  constructor
  · rintro ⟨y, hy, he⟩
    have hc : x.val - y ∈ P ⊓ ker f :=
      ⟨P.sub_mem x.property (h hy), mem_ker.mpr (by rw [map_sub, he, sub_self])⟩
    refine ⟨Quotient.mk ⟨_, hc⟩, ?_⟩
    rw [map_mk, mk_eq_mk_iff]
    change x.val - y - x.val ∈ Q
    rw [sub_right_comm, sub_self, zero_sub]
    exact Q.neg_mem hy
  · rintro ⟨w, hw⟩
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ w
    rw [map_mk, mk_eq_mk_iff] at hw
    refine ⟨x.val - y.val, ?_, ?_⟩
    · rw [← neg_sub]
      exact Q.neg_mem hw
    · rw [map_sub, mem_ker.mp y.property.2, sub_zero]

/-- Finiteness descends to both induced layers when the base is Noetherian. -/
theorem finite_inf_ker_map [IsNoetherianRing R] (h : Q ≤ P)
    [Module.Finite R (P.Subquotient Q)] :
    Module.Finite R ((P ⊓ ker f).Subquotient (Q ⊓ ker f)) ∧
    Module.Finite R ((P.map f).Subquotient (Q.map f)) := by
  obtain ⟨-, hi, hs⟩ := shortExact_inf_ker_map f h
  exact ⟨Module.Finite.of_injective _ hi, Module.Finite.of_surjective _ hs⟩

end Submodule.Subquotient

open scoped Pointwise

universe v

/-- Dimensions of the induced reductions add to the original dimension.
The same statement applies to a single step and to a full period. -/
theorem Submodule.finrank_subquotient_smul_eq_add
    {R G H N : Type*} {M : Type v} [Ring R] [StrongRankCondition R] [HasRankNullity.{v} R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Monoid G] [DistribMulAction G M] [SMulCommClass G R M]
    [Group H] [DistribMulAction H N] [SMulCommClass H R N]
    {T : G} {T' : H} {f : M →ₗ[R] N} {P : Submodule R M} (ht : T • P ≤ P)
    (he : ∀ x, f (T • x) = T' • f x) [Module.Finite R (P.Subquotient (T • P))] :
    finrank R (P.Subquotient (T • P)) =
      finrank R ((P ⊓ ker f).Subquotient (T • (P ⊓ ker f))) +
        finrank R ((P.map f).Subquotient (T' • P.map f)) := by
  obtain ⟨hex, hi, hs⟩ := Subquotient.shortExact_inf_ker_map f ht
  have hm : T' • P.map f = (T • P).map f :=
    Submodule.smul_map_restrictScalars_of_forall f T' T (fun x ↦ (he x).symm) P
  rw [LinearMap.smul_inf_ker_of_intertwines he
    (fun _ hx ↦ MulAction.injective T' (hx.trans (smul_zero _).symm)), hm]
  exact hex.finrank_eq_add hi hs
