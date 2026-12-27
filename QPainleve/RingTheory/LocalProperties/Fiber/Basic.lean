/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Detecting surjectivity and bijectivity on closed fibers

For a map into a finite module, surjectivity can be checked over the residue
fields at maximal ideals. This is the closed-point form of the fiber criterion
in `TauCeti.RingTheory.LocalProperties.Fiber`.
-/

public section

namespace LinearMap

/-- A fiber fails to be surjective precisely on the support of the cokernel. -/
theorem notMem_support_cokernel_iff_surjective_baseChange {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (p : PrimeSpectrum R) :
    p ∉ Module.support R (N ⧸ range f) ↔
      Function.Surjective (f.baseChange p.asIdeal.ResidueField) := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton, ← Submodule.baseChange_eq_top_iff_subsingleton,
    ← LinearMap.range_baseChange, LinearMap.range_eq_top]

/-- A linear map into a finite module is surjective if it is surjective after
tensoring with the residue field of each maximal ideal. -/
theorem surjective_of_lTensor_residueField_maximal {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (h : ∀ (m : Ideal R) [m.IsMaximal],
      Function.Surjective (f.lTensor m.ResidueField)) :
    Function.Surjective f := by
  let (m : {m : Ideal R // m.IsMaximal}) : m.val.IsMaximal := m.property
  refine (surjective_iff_forall_surjective_lTensor
    (P := fun m : {m : Ideal R // m.IsMaximal} ↦ m.val.ResidueField)
    (fun m hm ↦ ⟨⟨m, hm⟩,
      Ideal.smul_top_ne_top_of_le_ker_algebraMap m.ker_algebraMap_residueField.ge⟩) f).mpr ?_
  exact fun m ↦ @h m.val m.property

open IsLocalRing Module Function

/-- A map from a finite module to a projective module over a local ring is
bijective if its closed fiber is bijective. The target need not be finite. -/
theorem bijective_of_bijective_lTensor_residueField {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Projective R N] (f : M →ₗ[R] N)
    (h : Bijective (f.lTensor (ResidueField R))) : Bijective f := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_iff_forall_injective_lTensor_residueField.mpr (by
    intro I hI
    obtain rfl := IsLocalRing.eq_maximalIdeal hI
    let e := (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toLinearEquiv
    rw [← EquivLike.injective_comp (e.rTensor M), ← LinearEquiv.coe_toLinearMap, ← coe_comp,
      LinearEquiv.coe_rTensor, lTensor_comp_rTensor, ← rTensor_comp_lTensor, coe_comp]
    exact (e.rTensor N).injective.comp h.1)
  refine ⟨injective_of_comp_eq_id _ _ hr, fun x ↦ ⟨r x, ?_⟩⟩
  let p := (LinearMap.id : N →ₗ[R] N) - f ∘ₗ r
  have hp : p.lTensor (ResidueField R) = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨y, rfl⟩ := h.surjective z
    unfold p
    rw [lTensor_sub, lTensor_id, lTensor_comp, LinearMap.sub_apply,
      id_apply, comp_apply, ← comp_apply (r.lTensor _), ← lTensor_comp, hr, lTensor_id,
      id_apply, sub_self, LinearMap.zero_apply]
  -- Projectivity lets us detect a fixed vector of the complement in a finite free module.
  let y := p x
  have hy : p y = y := by
    have hz : r (f (r x)) = r x := DFunLike.congr_fun hr _
    simp [p, y, hz]
  obtain ⟨n, b, a, hab⟩ := (toSpanSingleton R N y).exists_comp_comp_eq_self_of_projective
  have hz : a (b y) = y := by simpa using DFunLike.congr_fun hab 1
  let g := LinearMap.id - b ∘ₗ p ∘ₗ a
  have hg : Injective g := by
    apply g.injective_of_lTensor_residueField_injective
    simp only [g, lTensor_sub, lTensor_comp, hp, zero_comp, comp_zero, lTensor_id]
    exact fun _ _ he ↦ by simpa using he
  have he : b y = 0 := hg (by simp [g, hz, hy])
  have hy0 : y = 0 := hz.symm.trans (by rw [he, map_zero])
  exact (sub_eq_zero.mp hy0).symm

end LinearMap

open IsLocalRing TensorProduct

/-- A projective module over a local ring is finite if its closed fiber is finite. -/
theorem Module.Finite.of_finite_residueField_tensorProduct {R N : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup N] [Module R N] [Module.Projective R N]
    [Module.Finite (ResidueField R) (ResidueField R ⊗[R] N)] : Module.Finite R N := by
  let k := ResidueField R
  let b := Module.finBasis k (k ⊗[R] N)
  let c := Pi.basisFun R (Fin (Module.finrank k (k ⊗[R] N)))
  choose v hv using fun i ↦ TensorProduct.mk_surjective R N k residue_surjective (b i)
  let f := c.constr R v
  have he : f.baseChange k = ((c.baseChange k).equiv b (Equiv.refl _)).toLinearMap := by
    apply (c.baseChange k).ext
    intro i
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply, Module.Basis.baseChange_apply,
      LinearMap.baseChange_tmul, Module.Basis.constr_basis]
    exact hv i
  apply Module.Finite.of_surjective f
  apply (f.bijective_of_bijective_lTensor_residueField ?_).surjective
  rw [← LinearMap.baseChange_eq_lTensor, he]
  exact LinearEquiv.bijective _
