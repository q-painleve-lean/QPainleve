/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension
import TauCeti.Algebra.Module.Submodule.LinearMap.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic

/-!
# Base change of a kernel with relatively flat quotient

If a surjection of `A`-modules has target flat over the ground ring `R`, then pulling
the kernel back along any `R → S` gives the kernel of the pulled-back map. We use
the coefficient algebra `A ⊗[R] S` without any flatness condition on `S`.
-/

public noncomputable section

open scoped TensorProduct

namespace LinearMap

variable {R A M Q : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [AddCommGroup Q] [Module A Q] [Module R Q]
    [IsScalarTower R A Q] [Module.Flat R Q]
    (f : M →ₗ[A] Q) (hf : Function.Surjective f) (S : Type*) [Ring S] [Algebra R S]

/-- Pullback of a kernel whose quotient is flat over the base, as a linear equivalence
onto the actual kernel inside the new ambient module. -/
def kerBaseChangeEquivOfRestrictFlat (hf : Function.Surjective f) :
    (A ⊗[R] S) ⊗[A] f.ker ≃ₗ[A ⊗[R] S] (f.baseChange (A ⊗[R] S)).ker := by
  have hi := f.baseChange_ker_subtype_injective_of_surjective_of_flat (R := R) hf S
  rw [baseChange_eq_lTensor] at hi
  exact (f.ker.baseChangeEquivOfInjective hi).trans
    (LinearEquiv.ofEq _ _ (ker_baseChange_of_surjective _ f hf).symm)

/-- The comparison induces the pulled-back inclusion on all tensors. -/
@[simp]
theorem kerBaseChangeEquivOfRestrictFlat_apply (z : (A ⊗[R] S) ⊗[A] f.ker) :
    ↑(kerBaseChangeEquivOfRestrictFlat f S hf z) = f.ker.subtype.baseChange (A ⊗[R] S) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp [kerBaseChangeEquivOfRestrictFlat]
  | add z w hz hw => simp [hz, hw]

/-- On pure tensors the kernel comparison is the original inclusion on the second
factor. -/
theorem kerBaseChangeEquivOfRestrictFlat_tmul (a : A ⊗[R] S) (x : f.ker) :
    ↑(kerBaseChangeEquivOfRestrictFlat f S hf (a ⊗ₜ[A] x)) = a ⊗ₜ[A] (x : M) := by
  rw [kerBaseChangeEquivOfRestrictFlat_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]

/-- The inverse comparison removes the original inclusion on a kernel tensor. -/
@[simp]
theorem kerBaseChangeEquivOfRestrictFlat_symm_tmul (a : A ⊗[R] S) (x : f.ker)
    (h : a ⊗ₜ[A] (x : M) ∈ (f.baseChange (A ⊗[R] S)).ker) :
    (kerBaseChangeEquivOfRestrictFlat f S hf).symm ⟨a ⊗ₜ[A] (x : M), h⟩ = a ⊗ₜ[A] x := by
  apply (kerBaseChangeEquivOfRestrictFlat f S hf).symm_apply_eq.mpr
  exact Subtype.ext (kerBaseChangeEquivOfRestrictFlat_tmul f hf S a x).symm

end LinearMap

namespace Submodule

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    (N : Submodule A M) [Module.Flat R (M ⧸ N)] (S : Type*) [Ring S] [Algebra R S]

/-- Pulling a relatively flat quotient back along the base preserves the submodule
as the full kernel of the pulled-back projection. Flatness of the quotient over
`R` suffices even when both rings in the coefficient square have zero-divisors. -/
def baseChangeQuotientKerEquiv :
    (A ⊗[R] S) ⊗[A] N ≃ₗ[A ⊗[R] S] (N.mkQ.baseChange (A ⊗[R] S)).ker :=
  (LinearEquiv.baseChange _ _ _ _ (LinearEquiv.ofEq _ _ N.ker_mkQ.symm)).trans
    (N.mkQ.kerBaseChangeEquivOfRestrictFlat S N.mkQ_surjective)

@[simp]
theorem baseChangeQuotientKerEquiv_apply (z : (A ⊗[R] S) ⊗[A] N) :
    ↑(N.baseChangeQuotientKerEquiv S z) = N.subtype.baseChange (A ⊗[R] S) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [baseChangeQuotientKerEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      LinearMap.kerBaseChangeEquivOfRestrictFlat_tmul, LinearMap.baseChange_tmul]
    rfl
  | add z w hz hw => simp [hz, hw]

theorem baseChangeQuotientKerEquiv_tmul (a : A ⊗[R] S) (x : N) :
    ↑(baseChangeQuotientKerEquiv N S (a ⊗ₜ[A] x)) = a ⊗ₜ[A] (x : M) := by
  rw [baseChangeQuotientKerEquiv_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply]

/-- The inverse quotient-kernel comparison on the tensor of a submodule element. -/
@[simp]
theorem baseChangeQuotientKerEquiv_symm_tmul (a : A ⊗[R] S) (x : N)
    (h : a ⊗ₜ[A] (x : M) ∈ (N.mkQ.baseChange (A ⊗[R] S)).ker) :
    (baseChangeQuotientKerEquiv N S).symm ⟨a ⊗ₜ[A] (x : M), h⟩ = a ⊗ₜ[A] x := by
  apply (baseChangeQuotientKerEquiv N S).symm_apply_eq.mpr
  exact Subtype.ext (baseChangeQuotientKerEquiv_tmul N S a x).symm

omit [Module.Flat R (M ⧸ N)] in
/-- An inclusion with relatively flat quotient stays injective after an arbitrary
change of ground ring, even if the new algebra is nonflat. -/
theorem baseChange_inclusion_injective_of_flat {N L : Submodule A M} (h : N ≤ L)
    [Module.Flat R (L ⧸ N.comap L.subtype)] :
    Function.Injective ((inclusion h).baseChange (A ⊗[R] S)) := by
  let e := (comapSubtypeEquivOfLe h).symm
  have he : inclusion h = (N.comap L.subtype).subtype.comp e.toLinearMap := rfl
  rw [he, LinearMap.baseChange_comp, LinearMap.coe_comp]
  have hi := (N.comap L.subtype).mkQ.baseChange_ker_subtype_injective_of_surjective_of_flat
    (R := R) (N.comap L.subtype).mkQ_surjective S
  rw [ker_mkQ] at hi
  exact hi.comp (LinearEquiv.baseChange _ _ _ _ e).injective

omit [Module.Flat R (M ⧸ N)] in
/-- The composite inclusion along a descending flag remains injective after base
change when all successive quotients are flat over the ground ring. -/
theorem baseChange_inclusion_injective_of_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hf : ∀ i < d, Module.Flat R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    : ∃ h : L d ≤ L 0, Function.Injective ((inclusion h).baseChange (A ⊗[R] S)) := by
  induction d with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    rw [show inclusion (le_refl (L 0)) = LinearMap.id from rfl, LinearMap.baseChange_id]
    exact Function.injective_id
  | succ d ih =>
    have hd := Nat.lt_succ_self d
    have hl := hle d hd
    obtain ⟨ha, hi⟩ := ih (fun i hi ↦ hle i (hi.trans hd)) (fun i hi ↦ hf i (hi.trans hd))
    refine ⟨hl.trans ha, ?_⟩
    let := hf d hd
    rw [← inclusion_comp_inclusion hl ha, LinearMap.baseChange_comp, LinearMap.coe_comp]
    exact hi.comp (baseChange_inclusion_injective_of_flat S hl)

end Submodule
