/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.StrictTransform
public import QPainleve.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Ideal.AffineBlowup.Basic

/-!
# Exceptional multiplicity on an affine blowup chart

On a chart indexed by a regular element of order one, an equation of order `m` pulls
back to the exceptional parameter to the power `m` times a strict-transform equation.
The latter generates the kernel of restriction to the localized hypersurface.

The calculation uses Tau Ceti's fraction description `Ideal.mem_affineBlowup_iff` and
`Ideal.AssociatedGraded.mul_notMem_pow_succ` for multiplication of initial forms.
-/

public section

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {I : Ideal R} {a : R} [IsLocalization.Away a S]

local notation "B" => I.affineBlowup a S
local notation "aB" => algebraMap R B a

/-- An element of `I ^ m` pulls back to a multiple of the `m`th power of the exceptional
parameter on every chart indexed by an element of `I`. -/
theorem pow_dvd_algebraMap_affineBlowup (ha : a ∈ I) {m : ℕ} {f : R}
    (hf : f ∈ I ^ m) : aB ^ m ∣ algebraMap R B f := by
  let q : S := (IsLocalization.Away.algebraMap_isUnit (S := S) a).unit⁻¹ ^ m *
    algebraMap R S f
  have hq : algebraMap R S a ^ m * q = algebraMap R S f := by
    simp [q, ← mul_assoc, ← mul_pow]
  refine ⟨⟨q, (mem_affineBlowup_iff ha).mpr ⟨m, f, hf, hq⟩⟩, Subtype.ext hq.symm⟩

private theorem mem_pow_iff_of_affineBlowup_fraction [NoZeroDivisors I.AssociatedGraded]
    (ha : a ∈ I) (ha₂ : a ∉ I ^ 2) (haReg : a ∈ nonZeroDivisors R)
    {m n : ℕ} {z : B} {x : R} (hx : aB ^ n * z = algebraMap R B x) :
    aB ^ m ∣ z ↔ x ∈ I ^ (n + m) := by
  have reg : IsLeftRegular aB := isRegular_algebraMap_affineBlowup.left
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨k, y, hy, hw⟩ := (mem_affineBlowup_iff ha).mp w.property
    have hinj : Function.Injective (algebraMap R S) :=
      IsLocalization.injective S ((Submonoid.powers_le).mpr haReg)
    have heq : a ^ k * x = a ^ (n + m) * y := hinj (by
      have hx' := congrArg Subtype.val hx
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap] at hx'
      simp only [map_mul, map_pow, ← hx', ← hw, pow_add]
      ring)
    apply (pow_mul_mem_pow_add_iff_of_notMem_sq ha ha₂ k (n + m) x).mp
    rw [heq, Nat.add_comm k, pow_add]
    exact mul_mem_mul (pow_mem_pow ha _) hy
  · intro h
    obtain ⟨w, hw⟩ := pow_dvd_algebraMap_affineBlowup (S := S) ha h
    refine ⟨w, (reg.pow n) ?_⟩
    -- Write the equality of the two values of the multiplication map as a product.
    change aB ^ n * z = aB ^ n * (aB ^ m * w)
    rw [hx, hw, pow_add, mul_assoc]

end Ideal
