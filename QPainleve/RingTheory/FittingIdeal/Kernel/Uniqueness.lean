/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Kernel.Evaluation
import QPainleve.RingTheory.Flat.FaithfullyFlat.Finite
import QPainleve.RingTheory.Flat.FaithfullyFlat.Tensor
import TauCeti.Algebra.Module.Submodule.LinearMap.Basic

/-! # Uniqueness of a solution line inducing an isomorphism -/

public section

open Function Module TauCeti TensorProduct

universe u

namespace LinearMap

variable {R M N V W : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N) (b : M →ₗ[R] V →ₗ[R] W) (S : Type u) [CommRing S] [Algebra R S]
    (hd : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] [Algebra S K]
      [IsScalarTower R S K], ∀ x : K ⊗[R] M, x ∈ ker (d.baseChange K) → x ≠ 0 →
        Bijective (b.baseChange₂ K x))

local notation "C" => (Dual R M ⧸ range d.dualMap)
local notation "Sol" => ker (d.baseChange S)
local notation "F" => TensorProduct.lift (LinearMap.comp (b.baseChange₂ S) (Submodule.subtype Sol))
local notation "I" => fittingIdeal R C 0

variable [Module.Finite S (S ⊗[R] V)] [Module.Finite S (S ⊗[R] W)]
    [Projective S (S ⊗[R] W)]


variable [FaithfulSMul S (S ⊗[R] W)]

include hd hb

/-- A submodule of solutions acting jointly surjectively must already be
the full kernel. No line or direct-summand hypothesis on it is needed. -/
theorem eq_ker_baseChange_of_surjective_lift
    {P : Submodule S (S ⊗[R] M)} (hp : P ≤ Sol)
    (hs : Surjective (TensorProduct.lift ((b.baseChange₂ S).comp P.subtype))) :
    P = Sol := by
  let j := Submodule.inclusion hp
  have he : (F).comp (j.rTensor (S ⊗[R] V)) =
      TensorProduct.lift ((b.baseChange₂ S).comp P.subtype) := by
    ext
    rfl
  have he' : Surjective ((F) ∘ j.rTensor (S ⊗[R] V)) := by
    rw [← coe_comp, he]
    exact hs
  have h := (d.surjective_lift_ker_baseChange_iff_fittingIdeal_le_ker b S hd hb).mp he'.of_comp
  have hF := d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h
  have := d.invertible_ker_baseChange_of_geometric S hd h
  have : Module.FaithfullyFlat S ↥Sol :=
    Module.FaithfullyFlat.of_finite_of_faithfulSMul
  have : Module.FaithfullyFlat S (S ⊗[R] W) :=
    Module.FaithfullyFlat.of_finite_of_faithfulSMul
  have : Module.FaithfullyFlat S (S ⊗[R] V) :=
    Module.FaithfullyFlat.of_tensorProduct_of_faithfullyFlat_left
      (L := ↥Sol) (W := S ⊗[R] W)
      (LinearEquiv.ofBijective (F) hF)
  have hj : Surjective j := by
    apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective S (S ⊗[R] V)
      (N := ↥P) (N' := ↥Sol) j).mp
    apply (lTensor_surj_iff_rTensor_surj _ j).mpr
    exact he'.of_comp_left hF.1
  exact (Submodule.inclusion_surjective_iff hp).mp hj

/-- The closed condition represents the existence of a unique solution
line inducing an isomorphism, without a choice of generator. -/
theorem existsUnique_invertible_bijective_lift_iff_fittingIdeal_le_ker :
    (∃! P : Submodule S (S ⊗[R] M), P ≤ Sol ∧ Module.Invertible S P ∧
      Bijective (TensorProduct.lift ((b.baseChange₂ S).comp P.subtype))) ↔
      I ≤ RingHom.ker (algebraMap R S) := by
  constructor
  · rintro ⟨P, ⟨hp, _, he⟩, _⟩
    obtain rfl := d.eq_ker_baseChange_of_surjective_lift b S hd hb hp he.2
    exact (d.bijective_lift_ker_baseChange_iff_fittingIdeal_le_ker b S hd hb).mp he
  · intro h
    exact ⟨Sol, ⟨le_rfl, d.invertible_ker_baseChange_of_geometric S hd h,
      d.bijective_lift_ker_baseChange_of_fittingIdeal_le_ker b S hd hb h⟩,
      fun P ⟨hp, _, he⟩ ↦ d.eq_ker_baseChange_of_surjective_lift b S hd hb hp he.2⟩

end LinearMap
