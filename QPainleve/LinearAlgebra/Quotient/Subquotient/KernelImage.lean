/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import QPainleve.Algebra.Module.Submodule.Pointwise.Intertwine
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Exact
import Mathlib.Algebra.Exact.Basic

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
  let i := (LinearMap.id : M →ₗ[R] M).restrict (p := P ⊓ ker f) (q := P)
    fun _ hx ↦ hx.1
  let π := f.restrict (p := P) (q := P.map f) fun _ hx ↦ mem_map_of_mem hx
  have hex : Function.Exact i π := by
    rw [LinearMap.exact_iff]
    simp only [i, π, ker_restrict, range_restrict, Submodule.map_id, comap_inf, comap_subtype_self,
      top_inf_eq]
  have hi : (Q ⊓ ker f).comap (P ⊓ ker f).subtype ≤ (Q.comap P.subtype).comap i :=
    fun _ hx ↦ hx.1
  have hπ : Q.comap P.subtype ≤ ((Q.map f).comap (P.map f).subtype).comap π :=
    fun _ hx ↦ mem_map_of_mem hx
  have ei : map (p := P ⊓ ker f) (q := Q ⊓ ker f) (p' := P) (q' := Q)
      LinearMap.id inf_le_left inf_le_left = mapQ _ _ i hi := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mkQ_apply, map_mk, mapQ_apply]
    rfl
  have ep : map (p := P) (q := Q) (p' := P.map f) (q' := Q.map f)
      f (le_comap_map ..) (le_comap_map ..) = mapQ _ _ π hπ := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mkQ_apply, map_mk, mapQ_apply]
    rfl
  rw [ei, ep, hex.exact_mapQ_iff hi hπ]
  dsimp only [π]
  rw [LinearMap.map_restrict, map_comap_subtype, inf_eq_right.mpr h]
  exact inf_le_right

/-- Finiteness descends to both induced layers when the original layer is Noetherian. -/
theorem finite_inf_ker_map (h : Q ≤ P)
    [IsNoetherian R (P.Subquotient Q)] :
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
    [Monoid H] [DistribMulAction H N] [SMulCommClass H R N]
    {T : G} {T' : H} {f : M →ₗ[R] N} {P : Submodule R M} (ht : T • P ≤ P)
    (he : ∀ x, f (T • x) = T' • f x) (hi : ∀ y : N, T' • y = 0 → y = 0)
    [Module.Finite R (P.Subquotient (T • P))] :
    finrank R (P.Subquotient (T • P)) =
      finrank R ((P ⊓ ker f).Subquotient (T • (P ⊓ ker f))) +
        finrank R ((P.map f).Subquotient (T' • P.map f)) := by
  obtain ⟨hex, h₁, hs⟩ := Subquotient.shortExact_inf_ker_map f ht
  have hm : T' • P.map f = (T • P).map f :=
    Submodule.smul_map_restrictScalars_of_forall f T' T (fun x ↦ (he x).symm) P
  rw [LinearMap.smul_inf_ker_of_intertwines he hi, hm]
  exact hex.finrank_eq_add h₁ hs
