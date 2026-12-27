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
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.LinearAlgebra.Projection.LeftInverse
import TauCeti.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.Dual.BaseChange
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

open IsLocalRing Module Function TensorProduct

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
    apply (comp_eq_zero_iff_of_surjective h.surjective _).mp
    rw [← lTensor_comp, show p ∘ₗ f = 0 from id_sub_comp_comp_of_comp_eq_id hr, lTensor_zero]
  have hi : IsIdempotentElem p := isIdempotentElem_id_sub_comp_of_comp_eq_id hr
  have hp0 : p = 0 := by
    by_contra hn
    -- A nonzero projective complement has a linear form taking the value one.
    have := LinearMap.IsIdempotentElem.projective_range hi
    have : Nontrivial (range p) := Submodule.nontrivial_iff_ne_bot.mpr (range_eq_bot.not.mpr hn)
    obtain ⟨⟨_, z, rfl⟩, d, hd⟩ := Projective.exists_dual_apply_eq_one_of_isLocalRing
      (R := R) (M := range p)
    have hz : p.rangeRestrict (p z) = p.rangeRestrict z := Subtype.ext congr($hi.eq z)
    change d (p.rangeRestrict z) = 1 at hd
    have he := congrArg (Dual.baseChange (ResidueField R) (d ∘ₗ p.rangeRestrict))
      (DFunLike.congr_fun hp (1 ⊗ₜ[R] z))
    simp [hz, hd] at he
  exact DFunLike.congr_fun (sub_eq_zero.mp hp0).symm x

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
