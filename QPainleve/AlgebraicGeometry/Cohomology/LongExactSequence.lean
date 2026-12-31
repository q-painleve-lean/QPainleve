/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.Algebra.Exact.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Cohomology of short exact sequences

Vanishing for the quotient in two consecutive degrees makes the first arrow of a
short exact sequence an isomorphism on cohomology in the higher degree.
If the middle term has no first cohomology, bijectivity of the second arrow
on sections detects vanishing in degrees zero and one for the kernel.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- The first arrow of a short exact sequence induces a bijection in degree `q`
if the quotient has zero cohomology in degree `q` and, when `q > 0`, in degree `q - 1`. -/
theorem bijective_cohomologyMap_of_subsingleton_quotient {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₃ : Subsingleton (Cohomology S.X₃ q))
    (hprev : q ≠ 0 → Subsingleton (Cohomology S.X₃ (q - 1))) :
    Function.Bijective (cohomologyMap S.f q) := by
  cases q with
  | zero =>
    have := hS.mono_f
    exact ⟨cohomologyMap_injective S.f,
      fun y ↦ (exact_cohomologyMap_cohomologyMap hS 0 y).mp (h₃.elim _ _)⟩
  | succ q => exact cohomologyMap_f_bijective hS q (q + 1) rfl (hprev q.succ_ne_zero) h₃

/-- A quotient induces a bijection in degree `q` if its kernel has vanishing cohomology
in degrees `q` and `q + 1`. -/
theorem bijective_cohomologyMap_of_subsingleton_kernel {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (q : ℕ)
    (h₁ : Subsingleton (Cohomology S.X₁ q)) (hnext : Subsingleton (Cohomology S.X₁ (q + 1))) :
    Function.Bijective (cohomologyMap S.g q) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_,
    cohomologyMap_surjective hS q (q + 1) rfl hnext⟩
  obtain ⟨z, rfl⟩ := (exact_cohomologyMap_cohomologyMap hS q x).mp hx
  exact (congrArg _ (h₁.elim z 0)).trans (map_zero _)

/-- If the middle term has vanishing first cohomology, bijectivity on global
sections detects simultaneous vanishing of the first two cohomology groups
of the kernel. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.bijective_app_top_iff_subsingleton_cohomology
    {X : Scheme.{u}}
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : Subsingleton (Cohomology S.X₂ 1)) :
    Function.Bijective (S.g.app ⊤) ↔
      Subsingleton (Cohomology S.X₁ 0) ∧ Subsingleton (Cohomology S.X₁ 1) := by
  have := hS.mono_f
  constructor
  · intro h
    refine ⟨⟨fun x y ↦ cohomologyMap_injective S.f ?_⟩, ?_⟩
    · apply (cohomologyZeroEquiv S.X₂).injective
      rw [cohomologyZeroEquiv_cohomologyMap, cohomologyZeroEquiv_cohomologyMap]
      exact h.1 (((exact_app_of_mono hS.exact ⊤ _).mpr ⟨_, rfl⟩).trans
        ((exact_app_of_mono hS.exact ⊤ _).mpr ⟨_, rfl⟩).symm)
    have he := Function.Exact.surjective_iff_injective
      (exact_cohomologyMap_cohomologyδ hS 0 1 rfl) (exact_cohomologyδ_cohomologyMap hS 0 1 rfl)
    refine (he.mp ?_).subsingleton
    intro y
    obtain ⟨z, hz⟩ := h.2 (cohomologyZeroEquiv _ y)
    refine ⟨(cohomologyZeroEquiv _).symm z, (cohomologyZeroEquiv _).injective ?_⟩
    rwa [cohomologyZeroEquiv_cohomologyMap, AddEquiv.apply_symm_apply]
  · rintro ⟨h₀, h₁⟩
    refine ⟨?_, sections_surjective hS h₁⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_app_of_mono hS.exact ⊤ x).mp hx
    have := (cohomologyZeroEquiv S.X₁).surjective.subsingleton
    rw [Subsingleton.elim y 0, map_zero]

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Finiteness in degree `n` passes to extensions when the kernel has vanishing
cohomology in degree `n + 1`, without a Noetherian hypothesis. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.finite_cohomology
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ)
    [Module.Finite R (Cohomology S.X₁ n)] [Module.Finite R (Cohomology S.X₃ n)]
    (h : Subsingleton (Cohomology S.X₁ (n + 1))) :
    Module.Finite R (Cohomology S.X₂ n) := by
  apply Module.Finite.of_exact (exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS n)
  rw [coe_cohomologyMapBaseLinear]
  exact cohomologyMap_surjective hS n (n + 1) rfl h

/-- Projectivity of sections passes to extensions when the kernel has vanishing
first cohomology. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.projective_cohomology_zero
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Module.Projective R (Cohomology S.X₁ 0)] [Module.Projective R (Cohomology S.X₃ 0)]
    (h : Subsingleton (Cohomology S.X₁ 1)) :
    Module.Projective R (Cohomology S.X₂ 0) := by
  have := hS.mono_f
  have hi : Function.Injective (cohomologyMapBaseLinear R X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  have hs : Function.Surjective (cohomologyMapBaseLinear R X S.g 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_surjective hS 0 1 rfl h
  have hex := exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS 0
  exact Module.Projective.of_exact hi hs hex

end AlgebraicGeometry.Scheme.Modules
