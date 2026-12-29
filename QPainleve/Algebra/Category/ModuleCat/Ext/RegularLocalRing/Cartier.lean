/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularSequence.Cartier
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Basic

/-! # Residue field Ext into a regular hypersurface -/

public section

open CategoryTheory.Abelian CategoryTheory.Abelian.Ext IsLocalRing ModuleCat
  Pointwise RingTheory.Sequence

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- For a Cartier divisor through the closed point, Ext into its local ring
is a copy of the residue field in the top two degrees and vanishes elsewhere. -/
theorem ext_residueField_quotSpanSingleton {n : ℕ} (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    {x : R} (hx : IsSMulRegular R x) (hm : x ∈ maximalIdeal R) :
    Nonempty (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) n ≃ₗ[R]
      R ⧸ maximalIdeal R) ∧
    Nonempty (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) (n + 1) ≃ₗ[R]
      R ⧸ maximalIdeal R) ∧
    ∀ i : ℕ, i ≠ n → i ≠ n + 1 →
      Subsingleton (Ext.{u} (of R (R ⧸ maximalIdeal R)) (of R (R ⧸ Ideal.span {x})) i) := by
  obtain ⟨rs, hs, hl, hr⟩ := exists_parameters hd
  have hr := hr.toIsWeaklyRegular
  rw [← hs] at hm ⊢
  obtain ⟨η, hη⟩ := hr.exists_span_singleton_eq_top_ext_quotient
  refine ⟨⟨hr.extQuotSpanSingletonEquivOfMem hη hx hl.symm hm⟩, ?_, ?_⟩
  · rw [← hl]
    exact ⟨hr.topExtQuotientEquiv hη (Ideal.span {x}) ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (sup_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm))⟩
  · intro i hi hi'
    rw [← not_nontrivial_iff_subsingleton, hr.nontrivial_ext_quotSpanSingleton_iff hx, hl]
    simp [hi, hi']

end IsRegularLocalRing
