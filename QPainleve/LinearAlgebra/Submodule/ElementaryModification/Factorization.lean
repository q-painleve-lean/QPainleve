/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Scalar factorizations through injective linear maps

For an injection the scaled inverse with kernel multiplier one is the
unique backward map whose two composites are scalar multiplication.
The criterion descends to successive quotients along a surjection.
-/

public section

namespace LinearMap

variable {L N P : Type*} [CommRing L] [AddCommGroup N] [Module L N]
  [AddCommGroup P] [Module L P] {X : N →ₗ[L] P} {f : L}

/-- A scalar factoring through a linear map annihilates its cokernel. -/
theorem mem_annihilator_cokernel {Y : P →ₗ[L] N} (h : X ∘ₗ Y = f • LinearMap.id) :
    f ∈ Module.annihilator L (P ⧸ range X) := by
  exact Submodule.mem_annihilator_quotient_iff.mpr fun p ↦ ⟨Y p, DFunLike.congr_fun h p⟩

variable (hX : Function.Injective X)

include hX in
/-- An injection admits a unique backward map with both composites equal to
multiplication by a scalar precisely when that scalar kills the cokernel. -/
theorem existsUnique_backward_iff :
    (∃! Y : P →ₗ[L] N, X ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ X = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (P ⧸ range X) := by
  constructor
  · rintro ⟨Y, ⟨h, -⟩, -⟩
    exact mem_annihilator_cokernel h
  · intro h
    have hk : (1 : L) ∈ Module.annihilator L (ker X) := by
      simp [ker_eq_bot.mpr hX, Module.mem_annihilator]
    have hcomp : X ∘ₗ X.scaledInverse hk h = f • LinearMap.id := by
      rw [comp_scaledInverse, mul_one]
      rfl
    refine ⟨X.scaledInverse hk h, ⟨hcomp, ?_⟩, fun Y hY ↦ ?_⟩
    · rw [scaledInverse_comp, mul_one]
      rfl
    · exact (cancel_left hX).mp (hY.1.trans hcomp.symm)

/-- A square on forward arrows determines a square on backward arrows.
Only the receiving forward arrow has to be injective. -/
theorem backward_naturality {L N P N' P' : Type*} [CommSemiring L]
    [AddCommMonoid N] [Module L N] [AddCommMonoid P] [Module L P]
    {X : N →ₗ[L] P} {f : L} [AddCommMonoid N'] [Module L N']
    [AddCommMonoid P'] [Module L P'] {X' : N' →ₗ[L] P'} {Y : P →ₗ[L] N} {Y' : P' →ₗ[L] N'}
    {a : N →ₗ[L] N'} {b : P →ₗ[L] P'} (hX' : Function.Injective X')
    (h : X ∘ₗ Y = f • LinearMap.id) (h' : X' ∘ₗ Y' = f • LinearMap.id) (hsq : X' ∘ₗ a = b ∘ₗ X) :
    a ∘ₗ Y = Y' ∘ₗ b := by
  apply (cancel_left hX').mp
  rw [← comp_assoc, hsq, comp_assoc, h, ← comp_assoc b Y' X', h',
    comp_smul, smul_comp, comp_id, id_comp]

section Flag

variable {C : Type*} [AddCommGroup C] [Module L C] {π : P →ₗ[L] C}
  {U V : Submodule L C} (hπ : Function.Surjective π) (h : U ≤ V)

include hπ in
/-- The factorization criterion for the inverse images can be tested on the
original flag, including when its last step is zero. -/
theorem existsUnique_backward_comap_iff :
    let i := Submodule.inclusion (Submodule.comap_mono (f := π) h)
    (∃! Y : V.comap π →ₗ[L] U.comap π, i ∘ₗ Y = f • LinearMap.id ∧
      Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L (V.Subquotient U) := by
  dsimp only
  rw [existsUnique_backward_iff (Submodule.inclusion_injective _), Submodule.range_inclusion]
  rw [(π.comapSubquotientEquivOfSurjective hπ U V).annihilator_eq]

include hX hπ in
/-- At the last edge of a flag, use the given injection `X` itself as
the map onto the kernel. Its corestriction to the inverse image of `U`
admits a unique backward arrow exactly when `f` kills `U`. -/
theorem existsUnique_backward_codRestrict_iff (hex : Function.Exact X π) (U : Submodule L C) :
    let i := X.codRestrict (U.comap π) fun x ↦
      show π (X x) ∈ U from (hex.apply_apply_eq_zero x).symm ▸ U.zero_mem
    (∃! Y : U.comap π →ₗ[L] N, i ∘ₗ Y = f • LinearMap.id ∧ Y ∘ₗ i = f • LinearMap.id) ↔
      f ∈ Module.annihilator L U := by
  intro i
  have hi : Function.Injective i := fun _ _ he ↦ hX (congrArg Subtype.val he)
  have he : Function.Exact i (π.submoduleComap U) := by
    rw [LinearMap.exact_iff, ker_submoduleComap, hex.linearMap_ker_eq, range_codRestrict]
    rfl
  rw [existsUnique_backward_iff hi, (he.linearEquivOfSurjective
    (π.submoduleComap_surjective_of_surjective U hπ)).annihilator_eq]

end Flag

end LinearMap
