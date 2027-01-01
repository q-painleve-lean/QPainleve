/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.AdicCompletion.FilteredMap
public import QPainleve.Algebra.Module.LinearMap.Rescale

/-!
# Rescaling the parameter on a completed module

A coefficient-linear map rescaling the parameter preserves the principal
filtration. Commutation up to a scalar is preserved, including for
operators which are not invertible on a lattice.
-/

public noncomputable section

open Submodule

namespace AdicCompletion

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {z : S} {c : R}

local notation "I" => Ideal.span (singleton z : Set S)

section Parameter

variable {f : M →ₗ[R] N} (h : ∀ x, f (z • x) = c • z • f x)

include h

/-- The extension obeys the same rescaling rule on the formal module. -/
theorem mapFiltered_smul_of_rescale (x : AdicCompletion I M) :
    mapFiltered f (LinearMap.mem_pow_smul_top_of_rescale h) (z • x) =
      c • z • mapFiltered f (LinearMap.mem_pow_smul_top_of_rescale h) x := by
  apply ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have he : (z • x).val n = Submodule.Quotient.mk (z • y) := by
    rw [val_smul_apply, Submodule.Quotient.mk_smul, hy]
  rw [val_mapFiltered_of_eq _ _ he, val_smul_apply, val_smul_apply,
    val_mapFiltered_of_eq _ _ hy.symm, h, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

end Parameter

section Relations

variable {J : Ideal S} {f g : Module.End R M}
    (hf : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule S M), f x ∈ (J ^ n • ⊤ : Submodule S M))
    (hg : ∀ n : ℕ, ∀ x ∈ (J ^ n • ⊤ : Submodule S M), g x ∈ (J ^ n • ⊤ : Submodule S M))

/-- The commutation factor is unchanged by completion. -/
theorem mapFiltered_comp_apply_eq_smul (h : ∀ x, f (g x) = c • g (f x))
    (x : AdicCompletion J M) :
    mapFiltered f hf (mapFiltered g hg x) = c • mapFiltered g hg (mapFiltered f hf x) := by
  apply ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [val_mapFiltered_of_eq _ _ (val_mapFiltered_of_eq _ _ hy.symm), val_smul_apply,
    val_mapFiltered_of_eq _ _ (val_mapFiltered_of_eq _ _ hy.symm), h, Submodule.Quotient.mk_smul]

theorem val_mapFiltered_pow_of_eq (m : ℕ) {n : ℕ} {x : AdicCompletion J M} {y : M}
    (hy : x.val n = Submodule.Quotient.mk y) :
    ((mapFiltered f hf ^ m) x).val n = Submodule.Quotient.mk ((f ^ m) y) := by
  induction m with
  | zero => simpa using hy
  | succ m ih =>
    rw [pow_succ', pow_succ' f, mul_apply_eq_comp, mul_apply_eq_comp]
    exact val_mapFiltered_of_eq _ _ ih

@[simp] theorem mapFiltered_pow_of (m : ℕ) (x : M) :
    (mapFiltered f hf ^ m) (of J M x) = of J M ((f ^ m) x) :=
  ext fun _ ↦ val_mapFiltered_pow_of_eq hf m (y := x) rfl

end Relations

end AdicCompletion
