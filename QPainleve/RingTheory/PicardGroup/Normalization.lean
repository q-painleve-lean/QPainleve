/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.PicardGroup.Contraction
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Normalizing a module by an invertible module

An isomorphism of modules together with an isomorphism of their distinguished
lines acts on the normalized modules by the inverse dual on the first factor.
-/

public noncomputable section

open TensorProduct

open Module

variable {R : Type*} [CommSemiring R]
  {L L' L'' M M' M'' : Type*} [AddCommMonoid L] [Module R L]
  [AddCommMonoid L'] [Module R L'] [AddCommMonoid L''] [Module R L'']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid M''] [Module R M'']

namespace LinearEquiv

/-- The transition on modules normalized by the dual of the distinguished line. -/
def normalizedCongr (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M') :
    Dual R L ⊗[R] M ≃ₗ[R] Dual R L' ⊗[R] M' :=
  TensorProduct.congr e.symm.dualMap f

@[simp] theorem toLinearMap_normalizedCongr (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M') :
    (normalizedCongr e f).toLinearMap =
      TensorProduct.map e.symm.toLinearMap.dualMap f.toLinearMap := by rfl

@[simp] theorem normalizedCongr_tmul (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (ξ : Dual R L) (x : M) :
    normalizedCongr e f (ξ ⊗ₜ[R] x) = e.symm.dualMap ξ ⊗ₜ[R] f x := by rfl

@[simp] theorem normalizedCongr_refl :
    normalizedCongr (.refl R L) (.refl R M) = .refl R _ := by
  exact LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

@[simp] theorem normalizedCongr_symm (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M') :
    (normalizedCongr e f).symm = normalizedCongr e.symm f.symm := by rfl

theorem normalizedCongr_trans (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (e' : L' ≃ₗ[R] L'') (f' : M' ≃ₗ[R] M'') :
    (normalizedCongr e f).trans (normalizedCongr e' f') =
      normalizedCongr (e.trans e') (f.trans f') := by
  exact (TensorProduct.congr_trans e'.symm.dualMap f' e.symm.dualMap f).symm

/-- Simultaneous scalar ambiguity disappears on the normalized module. -/
@[simp] theorem normalizedCongr_smul (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M') (u : Rˣ) :
    normalizedCongr (u • e) (u • f) = normalizedCongr e f := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun ξ x ↦ ?_)
  simp only [LinearEquiv.coe_toLinearMap]
  have he : (u • e).symm.dualMap ξ = (↑u⁻¹ : R) • e.symm.dualMap ξ := by
    ext y
    simp
  rw [normalizedCongr_tmul, normalizedCongr_tmul, he, LinearEquiv.smul_apply,
    smul_tmul, smul_smul, Units.inv_mul, one_smul]

/-- For local transitions satisfying a cocycle identity up to a common scalar,
the normalized transitions satisfy the strict cocycle identity. -/
theorem normalizedCongr_cocycle (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (e' : L' ≃ₗ[R] L'') (f' : M' ≃ₗ[R] M'') (e'' : L ≃ₗ[R] L'') (f'' : M ≃ₗ[R] M'')
    (u : Rˣ) (he : e.trans e' = u • e'') (hf : f.trans f' = u • f'') :
    (normalizedCongr e f).trans (normalizedCongr e' f') = normalizedCongr e'' f'' := by
  rw [normalizedCongr_trans, he, hf, normalizedCongr_smul]

/-- The canonical map to Hom intertwines normalized transitions and conjugation. -/
theorem dualTensorHom_normalizedCongr (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M') (z : Dual R L ⊗[R] M) :
    dualTensorHom R L' M' (normalizedCongr e f z) = e.arrowCongr f (dualTensorHom R L M z) := by
  rw [← LinearEquiv.coe_toLinearMap (normalizedCongr e f), toLinearMap_normalizedCongr]
  rw [← LinearMap.lTensor_comp_rTensor, ← LinearMap.comp_apply, ← LinearMap.comp_assoc,
    dualTensorHom_comp_lTensor, LinearMap.comp_assoc, dualTensorHom_comp_rTensor_dualMap]
  rfl

/-- For finite projective sources, the Hom equivalence conjugates the transition. -/
theorem dualTensorHomEquiv_normalizedCongr [Module.Finite R L] [Projective R L]
    [Module.Finite R L'] [Projective R L'] (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (z : Dual R L ⊗[R] M) :
    dualTensorHomEquiv R L' M' (normalizedCongr e f z) =
      e.arrowCongr f (dualTensorHomEquiv R L M z) := by
  exact dualTensorHom_normalizedCongr e f z

@[simp] theorem contractLeft_normalizedCongr (e : L ≃ₗ[R] L') (z : Dual R L ⊗[R] L) :
    contractLeft R L' (normalizedCongr e e z) = contractLeft R L z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul ξ x => simp

end LinearEquiv

namespace Module.Invertible

open LinearEquiv (normalizedCongr normalizedCongr_smul normalizedCongr_tmul
  dualTensorHomEquiv_normalizedCongr)

variable [Module.Invertible R L]

/-- Every automorphism of an invertible module is a unique scalar unit. -/
def unitsEquivAut (R L : Type*) [CommSemiring R] [AddCommMonoid L] [Module R L]
    [Module.Invertible R L] : Rˣ ≃* (L ≃ₗ[R] L) :=
  (Units.mapEquiv (MulEquiv.ofBijective (toModuleEnd R (S := R) L)
    (toModuleEnd_bijective R L))).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv R L)

@[simp] theorem unitsEquivAut_apply (u : Rˣ) (x : L) :
    unitsEquivAut R L u x = (u : R) • x := by rfl

@[simp] theorem unitsEquivAut_symm_smul (e : L ≃ₗ[R] L) (x : L) :
    ((unitsEquivAut R L).symm e : R) • x = e x := by
  rw [← unitsEquivAut_apply, MulEquiv.apply_symm_apply]

@[simp] theorem unitsEquivAut_apply_symm (u : Rˣ) (x : L) :
    (unitsEquivAut R L u).symm x = (↑u⁻¹ : R) • x := by rfl

/-- There is a unique scalar adjustment realizing a prescribed transition on the line. -/
theorem existsUnique_smul_linearEquiv (e e' : L ≃ₗ[R] L') :
    ∃! u : Rˣ, u • e = e' := by
  obtain ⟨u, hu⟩ := (unitsEquivAut R L).surjective (e'.trans e.symm)
  refine ⟨u, ?_, fun v hv ↦ (unitsEquivAut R L).injective ?_⟩
  · ext x
    rw [LinearEquiv.smul_apply, ← map_smul, ← unitsEquivAut_apply, hu,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  · rw [hu, ← hv]
    ext x
    simp [LinearEquiv.smul_apply]

variable [Module.Invertible R L']

/-- The normalized line has a canonical trivialization, preserved by every
transition of the original line. -/
@[simp] theorem linearEquiv_normalizedCongr (e : L ≃ₗ[R] L') (z : Dual R L ⊗[R] L) :
    linearEquiv R L' (normalizedCongr e e z) = linearEquiv R L z := by
  exact LinearEquiv.contractLeft_normalizedCongr e z

/-- Tensoring back with the line recovers the original transition. -/
@[simp] theorem leftCancelDualEquiv_normalizedCongr (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (z : L ⊗[R] (Dual R L ⊗[R] M)) :
    leftCancelDualEquiv R L' M' (TensorProduct.congr e (normalizedCongr e f) z) =
      f (leftCancelDualEquiv R L M z) := by
  suffices (leftCancelDualEquiv R L' M').toLinearMap ∘ₗ
      (TensorProduct.congr e (normalizedCongr e f)).toLinearMap =
      f.toLinearMap ∘ₗ (leftCancelDualEquiv R L M).toLinearMap from DFunLike.congr_fun this z
  refine TensorProduct.ext_threefold' fun ℓ ξ x ↦ ?_
  simp

omit [Module.Invertible R L'] in
/-- Normalization forgets exactly simultaneous scalar multiplication.
In particular, two lifts inducing the same transition on the line are equal. -/
theorem normalizedCongr_eq_iff (e e' : L ≃ₗ[R] L') (f f' : M ≃ₗ[R] M') :
    normalizedCongr e f = normalizedCongr e' f' ↔
      ∃! u : Rˣ, u • e = e' ∧ u • f = f' := by
  constructor
  · intro h
    have : Module.Invertible R L' := .congr e
    obtain ⟨u, hu, hun⟩ := existsUnique_smul_linearEquiv e e'
    refine ⟨u, ⟨hu, ?_⟩, fun v hv ↦ hun v hv.1⟩
    ext x
    obtain ⟨z, rfl⟩ := (leftCancelDualEquiv R L M).surjective x
    rw [← leftCancelDualEquiv_normalizedCongr (u • e),
      ← leftCancelDualEquiv_normalizedCongr e', normalizedCongr_smul, hu, h]
  · rintro ⟨u, ⟨rfl, rfl⟩, _⟩
    exact (normalizedCongr_smul e f u).symm

/-- An inclusion of the distinguished line gives a canonical generator of its
normalized image by applying the inclusion to the inverse image of one. -/
theorem lTensor_linearEquiv_symm_one (i : L →ₗ[R] M) :
    i.lTensor (Dual R L) ((linearEquiv R L).symm 1) = (dualTensorHomEquiv R L M).symm i := by
  have he (z : Dual R L ⊗[R] L) (x : L) :
      dualTensorHom R L L z x = linearEquiv R L z • x := by
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', add_smul]
    | tmul ξ y => rw [dualTensorHom_apply, linearEquiv_tmul, apply_smul_comm]
  apply (dualTensorHomEquiv R L M).injective
  rw [LinearEquiv.apply_symm_apply]
  change dualTensorHom R L M (i.lTensor (Dual R L) _) = _
  rw [← LinearMap.comp_apply, dualTensorHom_comp_lTensor]
  ext x
  change i (dualTensorHom R L L ((linearEquiv R L).symm 1) x) = _
  rw [he, LinearEquiv.apply_symm_apply, one_smul]

/-- Compatibility with the line inclusion is exactly preservation of the
canonical vector obtained after tensoring by the dual line. -/
theorem normalizedCongr_section_iff (e : L ≃ₗ[R] L') (f : M ≃ₗ[R] M')
    (i : L →ₗ[R] M) (i' : L' →ₗ[R] M') :
    normalizedCongr e f (i.lTensor (Dual R L) ((linearEquiv R L).symm 1)) =
      i'.lTensor (Dual R L') ((linearEquiv R L').symm 1) ↔ ∀ x, f (i x) = i' (e x) := by
  rw [lTensor_linearEquiv_symm_one, lTensor_linearEquiv_symm_one,
    ← (dualTensorHomEquiv R L' M').injective.eq_iff, dualTensorHomEquiv_normalizedCongr,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.ext_iff,
    e.surjective.forall]
  simp

end Module.Invertible
