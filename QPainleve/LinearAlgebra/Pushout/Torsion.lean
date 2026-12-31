/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Pushout.Double
public import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Torsion in a split pushout

When the right module is torsion-free and the left leg has torsion cokernel,
mapping both sides into the right module kills exactly the torsion of the pushout.
-/

public noncomputable section

open Submodule

namespace LinearMap.Pushout

section

variable {R A M N : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : A →ₗ[R] M) (g : A →ₗ[R] N)
    (b : M →ₗ[R] N) (h : b.comp f = g) [Module.IsTorsionFree R N]
    (ht : Module.IsTorsion R (M ⧸ range f))

include ht in
/-- The kernel of the retraction is the full torsion submodule. -/
theorem ker_retract_eq_torsion : ker (retract f g b h) = torsion R (Pushout f g) := by
  refine le_antisymm ?_ (retract f g b h).torsion_le_ker
  intro z hz
  have hk := ht.of_surjective (cokerEquivKerRetract f g b h).surjective
  obtain ⟨a, ha⟩ := hk (x := ⟨z, hz⟩)
  exact (mem_torsion_iff _).mpr ⟨a, congrArg Subtype.val ha⟩

/-- Identify the torsion itself, with no choice of generators of the cokernel. -/
def cokerEquivTorsion : (M ⧸ range f) ≃ₗ[R] torsion R (Pushout f g) :=
  (cokerEquivKerRetract f g b h).trans (LinearEquiv.ofEq _ _ (ker_retract_eq_torsion f g b h ht))

@[simp] theorem coe_cokerEquivTorsion_mk (x : M) :
    (cokerEquivTorsion f g b h ht (Submodule.Quotient.mk x)).val =
      inl f g x - inr f g (b x) := by
  rw [cokerEquivTorsion, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_cokerEquivKerRetract_mk]

@[simp] theorem cokerEquivTorsion_symm_apply (z : torsion R (Pushout f g)) :
    (cokerEquivTorsion f g b h ht).symm z = (equivProdOfComp f g b h z.val).1 := by
  rw [cokerEquivTorsion, LinearEquiv.symm_trans_apply, cokerEquivKerRetract_symm_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]

end

section

open Ideal

variable {R : Type*} [Ring R] (I : Ideal R)

local notation "W" => Pushout I.subtype I.subtype
local notation "d" => (inl I.subtype I.subtype 1 - inr I.subtype I.subtype 1)

/-- The difference of the two unit vectors has precisely the given ideal
as its annihilator. -/
theorem torsionOf_inl_sub_inr_one : torsionOf R (W) d = I := by
  ext a
  rw [mem_torsionOf_iff, smul_inl_sub_inr_eq_zero_iff, smul_eq_mul, mul_one]

end

section

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] (I : Ideal R)

local notation "W" => Pushout I.subtype I.subtype

/-- When the ideal contains a nonzerodivisor, the torsion of the pushout
is precisely the residue summand. -/
def quotientEquivTorsion {u : R} (hu : u ∈ I) (hr : u ∈ R⁰) :
    (R ⧸ I) ≃ₗ[R] torsion R (W) :=
  (quotEquivOfEq _ _ I.range_subtype.symm).trans
    (cokerEquivTorsion I.subtype I.subtype LinearMap.id rfl (by
      rw [I.range_subtype]
      exact Ideal.isTorsion_quotient_of_mem hu hr))

-- On integer representatives the quotient map can simplify to a cast.
@[simp↓] theorem coe_quotientEquivTorsion_mk {u : R} (hu : u ∈ I) (hr : u ∈ R⁰) (x : R) :
    (quotientEquivTorsion I hu hr (Ideal.Quotient.mk I x)).val =
      inl I.subtype I.subtype x - inr I.subtype I.subtype x := by
  rw [← Ideal.Quotient.mk_eq_mk, quotientEquivTorsion, LinearEquiv.trans_apply,
    quotEquivOfEq_mk, coe_cokerEquivTorsion_mk, id_apply]

@[simp] theorem quotientEquivTorsion_symm_apply {u : R} (hu : u ∈ I) (hr : u ∈ R⁰)
    (z : torsion R (W)) :
    (quotientEquivTorsion I hu hr).symm z = (equivProdOfSubtype I z.val).2 := by
  obtain ⟨x, rfl⟩ := (quotientEquivTorsion I hu hr).surjective z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearEquiv.symm_apply_apply, coe_quotientEquivTorsion_mk, map_sub,
    equivProdOfSubtype_inl, equivProdOfSubtype_inr, Prod.snd_sub, ← Ideal.Quotient.mk_eq_mk,
    sub_zero]

end

end LinearMap.Pushout
