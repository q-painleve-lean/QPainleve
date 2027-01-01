/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Transport of semilinear isomorphisms between scalar extensions

The modules on either side can be arbitrary realizations of the two
scalar extensions. The isomorphism of the larger rings must restrict
to the given isomorphism of the smaller rings.
-/

public noncomputable section

open scoped TensorProduct

namespace IsBaseChange

variable {R S A B M N P Q : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra S B]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module S N]
    [AddCommMonoid P] [Module R P] [Module A P] [IsScalarTower R A P]
    [AddCommMonoid Q] [Module S Q] [Module B Q] [IsScalarTower S B Q]
    {i : M →ₗ[R] P} {j : N →ₗ[S] Q} (hi : IsBaseChange A i) (hj : IsBaseChange B j)
    {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    {τ : A →+* B} {τ' : B →+* A} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r))
    (e : M ≃ₛₗ[σ] N)

/-- The semilinear isomorphism between the two given scalar extensions. -/
def semilinearEquiv : P ≃ₛₗ[τ] Q :=
  hi.equiv.symm.trans ((e.baseChangeₛₗ (τ := τ) h).trans hj.equiv)

@[simp] theorem semilinearEquiv_apply (x : M) :
    hi.semilinearEquiv hj h e (i x) = j (e x) := by
  rw [semilinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    hi.equiv_symm_apply, LinearEquiv.baseChangeₛₗ_tmul (τ := τ) e h,
    map_one, hj.equiv_tmul, one_smul]

/-- Compatibility on the original module uniquely specifies the extension. -/
theorem eq_semilinearEquiv_iff (g : P ≃ₛₗ[τ] Q) :
    g = hi.semilinearEquiv hj h e ↔ ∀ x, g (i x) = j (e x) := by
  refine ⟨fun h₁ x ↦ by rw [h₁, semilinearEquiv_apply], fun h₁ ↦ ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext_on_range hi.span_range_eq_top
  intro x
  exact (h₁ x).trans (hi.semilinearEquiv_apply hj h e x).symm

/-- Recover the inverse on generators without choosing preimages
in either scalar extension. -/
@[simp] theorem semilinearEquiv_symm_apply (y : N) :
    (hi.semilinearEquiv hj h e).symm (j y) = i (e.symm y) := by
  rw [LinearEquiv.symm_apply_eq, semilinearEquiv_apply, LinearEquiv.apply_symm_apply]

section Tower

variable {C D U V : Type*} [CommSemiring C] [CommSemiring D]
    [Algebra A C] [Algebra B D] [Algebra R C] [Algebra S D]
    [IsScalarTower R A C] [IsScalarTower S B D]
    [AddCommMonoid U] [Module R U] [Module A U] [Module C U]
    [IsScalarTower R A U] [IsScalarTower A C U] [IsScalarTower R C U]
    [AddCommMonoid V] [Module S V] [Module B V] [Module D V]
    [IsScalarTower S B V] [IsScalarTower B D V] [IsScalarTower S D V]
    {k : P →ₗ[A] U} {l : Q →ₗ[B] V} (hk : IsBaseChange C k) (hl : IsBaseChange D l)
    {υ : C →+* D} {υ' : D →+* C} [RingHomInvPair υ υ'] [RingHomInvPair υ' υ]
    (h' : ∀ a, υ (algebraMap A C a) = algebraMap B D (τ a))

/-- The extension is transitive in both scalar towers. -/
theorem semilinearEquiv_comp :
    hk.semilinearEquiv hl h' (hi.semilinearEquiv hj h e) =
      (hi.comp hk).semilinearEquiv (hj.comp hl) (τ := υ) (by
        intro r
        rw [IsScalarTower.algebraMap_apply R A C, IsScalarTower.algebraMap_apply S B D, h', h])
        e := by
  rw [eq_semilinearEquiv_iff]
  intro x
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, semilinearEquiv_apply]

end Tower

section Square

variable {M' N' P' Q' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module S N']
    [AddCommMonoid P'] [Module R P'] [Module A P'] [IsScalarTower R A P']
    [AddCommMonoid Q'] [Module S Q'] [Module B Q'] [IsScalarTower S B Q']
    {i' : M' →ₗ[R] P'} {j' : N' →ₗ[S] Q'} (hi' : IsBaseChange A i') (hj' : IsBaseChange B j')
    (e' : M' ≃ₛₗ[σ] N')

/-- A square of extended semilinear isomorphisms commutes exactly when
the two composites on the original modules agree after the target map.
The latter need not be injective. -/
theorem semilinearEquiv_commutes_iff
    {b : M → M'} {c : N → N'} {u : P →ₗ[A] P'} {v : Q →ₗ[B] Q'}
    (hu : ∀ x, u (i x) = i' (b x)) (hv : ∀ y, v (j y) = j' (c y)) :
    (∀ x, v (hi.semilinearEquiv hj h e x) = hi'.semilinearEquiv hj' h e' (u x)) ↔
      ∀ x, j' (c (e x)) = j' (e' (b x)) := by
  refine ⟨fun H x ↦ ?_, fun H ↦ ?_⟩
  · simpa only [semilinearEquiv_apply, hu, hv] using H (i x)
  · have he : v.comp (hi.semilinearEquiv hj h e).toLinearMap =
        (hi'.semilinearEquiv hj' h e').toLinearMap.comp u := by
      apply LinearMap.ext_on_range hi.span_range_eq_top
      intro x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        semilinearEquiv_apply, hu, hv, H]
    exact LinearMap.congr_fun he

end Square

end IsBaseChange
