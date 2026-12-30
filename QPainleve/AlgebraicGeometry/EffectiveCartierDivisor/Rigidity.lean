/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus

/-! # Uniqueness of an effective divisor in a linear system of dimension zero -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open LineBundleClass Module

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

/-- An effective Cartier divisor with a one-dimensional space of sections
is the only effective representative of its class. -/
theorem eq_of_mk_eq_of_finrank_eq_one [IsIntegral X] {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hc : LineBundleClass.mk hI.toInvertibleSheaf = LineBundleClass.mk hJ.toInvertibleSheaf)
    (hd : finrank k Γ(hJ.toInvertibleSheaf.dual.obj, ⊤) = 1) : I = J := by
  let L := hJ.toInvertibleSheaf.dual
  have hL : LineBundleClass.mk hJ.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rw [show LineBundleClass.mk L = _ from (inv_mk hJ.toInvertibleSheaf).symm, inv_inv]
  obtain ⟨s, hs, hi⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff I).mpr
    ⟨hI, hc.trans hL⟩
  obtain ⟨t, ht, hj⟩ := (L.exists_ne_zero_zeroIdealSheaf_eq_iff J).mpr
    ⟨hJ, hL⟩
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' t ht).mp hd s
  have hc : c ≠ 0 := fun h ↦ hs (by rw [h, zero_smul])
  exact hi.symm.trans ((L.zeroIdealSheaf_base_smul (isUnit_iff_ne_zero.mpr hc) t).trans hj)

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
