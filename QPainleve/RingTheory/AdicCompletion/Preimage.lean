/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.Regular.Reduction
import QPainleve.Algebra.Module.Submodule.Range
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.QuotSMulTop

/-!
# Completing the preimage of a lattice

Let a scalar act surjectively on the source and injectively on the
target. If a map approximates a submodule modulo that scalar, restricting
to its preimage induces isomorphisms on all reductions and on completions.
In particular the map itself need not be injective.
-/

public noncomputable section

open scoped Pointwise
open Submodule Function

namespace LinearMap

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup M] [Module R M] {r : R} {f : W →ₗ[R] M} {L : Submodule R M}
    (hw : Surjective (fun x : W ↦ r • x)) (hm : IsSMulRegular M r)
    (h : L ≤ range f ⊔ r • L)

local notation "g" => submoduleComap f L

include hw hm in
private theorem comap_smul_top_le :
    (r • (⊤ : Submodule R L)).comap (g) ≤ r • ⊤ := by
  intro x hx
  obtain ⟨y, _, hy⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (mem_comap.mp hx)
  obtain ⟨z, hz⟩ := hw x
  have he : f z = y := by
    apply hm
    change r • f z = r • (y : M)
    change r • z = x at hz
    rw [← map_smul, hz]
    exact (congrArg Subtype.val hy).symm
  exact (mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨⟨z, mem_comap.mpr (he.symm ▸ y.property)⟩, mem_top, Subtype.ext hz⟩

include hw hm h

/-- Approximation at the first order identifies the reductions at every
order, including the trivial order zero. -/
theorem bijective_quotSMulTop_map_submoduleComap (n : ℕ) :
    Bijective (QuotSMulTop.map (r ^ n) g) := by
  have hi := comap_smul_top_le (f := f) (L := L) hw hm
  refine ⟨QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr
    ((hm.submodule L r).comap_pow_smul_top_le hi n),
    QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr ?_⟩
  have hs : range (g) ⊔ r • ⊤ = ⊤ := by
    apply Submodule.map_injective_of_injective L.subtype_injective
    rw [Submodule.map_sup, map_pointwise_smul, map_subtype_top, range_submoduleComap,
      map_subtype_submoduleOf, sup_comm, ← map_comap_eq]
    exact sup_map_comap_eq_of_le_sup_range f (L.smul_le_self_of_tower r) (by rwa [sup_comm])
  simpa only [Ideal.span_singleton_pow, ideal_span_singleton_smul] using
    sup_pow_smul_top_eq_top (I := Ideal.span {r}) (by rw [ideal_span_singleton_smul]; exact hs)
      (P := range (g)) n

variable [IsAdicComplete (Ideal.span {r}) L]

/-- Completing the preimage recovers the complete submodule, with the
extension of the original restricted map as comparison. -/
def adicCompletionComapEquiv : AdicCompletion (Ideal.span {r}) (L.comap f) ≃ₗ[R] L :=
  ((LinearEquiv.ofBijective (AdicCompletion.map (Ideal.span {r}) (g))
    ((hm.submodule L r).bijective_adicCompletion_map (f := g) (by
      have h₁ := bijective_quotSMulTop_map_submoduleComap hw hm h 1
      rwa [pow_one] at h₁))).restrictScalars R).trans
    (AdicCompletion.ofLinearEquiv (Ideal.span {r}) L).symm

@[simp] theorem adicCompletionComapEquiv_of (x : L.comap f) :
    adicCompletionComapEquiv hw hm h (AdicCompletion.of _ _ x) = ⟨f x, x.property⟩ := by
  rw [adicCompletionComapEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.ofBijective_apply, AdicCompletion.map_of, AdicCompletion.ofLinearEquiv_symm_of]
  rfl

@[simp] theorem of_adicCompletionComapEquiv (x : AdicCompletion (Ideal.span {r}) (L.comap f)) :
    AdicCompletion.of _ _ (adicCompletionComapEquiv hw hm h x) =
      AdicCompletion.map (Ideal.span {r}) g x := by
  rw [adicCompletionComapEquiv, LinearEquiv.trans_apply, AdicCompletion.of_ofLinearEquiv_symm,
    LinearEquiv.restrictScalars_apply, LinearEquiv.ofBijective_apply]

/-- The comparison is natural in maps on the preimages and on the
submodules that agree on the restricted expansions. -/
theorem adicCompletionComapEquiv_map {V N : Type*}
    [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {f' : V →ₗ[R] N} {L' : Submodule R N} [IsAdicComplete (Ideal.span {r}) L']
    (hv : Surjective (fun x : V ↦ r • x)) (hn : IsSMulRegular N r)
    (h' : L' ≤ range f' ⊔ r • L')
    (u : L.comap f →ₗ[R] L'.comap f') (b : L →ₗ[R] L')
    (he : ∀ x : L.comap f, f' (u x) = (b ⟨f x, x.property⟩ : N))
    (x : AdicCompletion (Ideal.span {r}) (L.comap f)) :
    adicCompletionComapEquiv hv hn h' (AdicCompletion.map (Ideal.span {r}) u x) =
      b (adicCompletionComapEquiv hw hm h x) := by
  have hc : f'.submoduleComap L' ∘ₗ u = b ∘ₗ g :=
    LinearMap.ext fun y ↦ Subtype.ext (he y)
  apply AdicCompletion.of_injective (Ideal.span {r}) L'
  rw [of_adicCompletionComapEquiv, ← AdicCompletion.map_of, of_adicCompletionComapEquiv]
  exact LinearMap.congr_fun (AdicCompletion.map_comp_eq_comp_map _ hc) x

end LinearMap
