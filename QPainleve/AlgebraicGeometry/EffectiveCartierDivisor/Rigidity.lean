/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-! # Uniqueness of an effective divisor in a linear system of dimension zero -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open LineBundleClass Module

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

/-- An effective Cartier divisor with a one-dimensional space of sections
is the only effective representative of its class. -/
theorem eq_of_mk_eq_of_finrank_eq_one {I J : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hc : LineBundleClass.mk hI.toInvertibleSheaf = LineBundleClass.mk hJ.toInvertibleSheaf)
    (hd : finrank k Γ(hJ.toInvertibleSheaf.dual.obj, ⊤) = 1) : I = J := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact Subsingleton.elim _ _
  let L := hJ.toInvertibleSheaf.dual
  have hL : LineBundleClass.mk hJ.toInvertibleSheaf = (LineBundleClass.mk L)⁻¹ := by
    rw [show LineBundleClass.mk L = _ from (inv_mk hJ.toInvertibleSheaf).symm, inv_inv]
  obtain ⟨s, hi⟩ := L.exists_zeroIdealSheaf_eq hI (hc.trans hL)
  obtain ⟨t, hj⟩ := L.exists_zeroIdealSheaf_eq hJ hL
  have hne {K : X.IdealSheafData} (hK : K.IsEffectiveCartier) {a : Γ(L.obj, ⊤)}
      (ha : L.zeroIdealSheaf a = K) : a ≠ 0 := by
    intro h
    exact hK.stalkIdeal_ne_bot x (by rw [← ha, h, L.zeroIdealSheaf_zero, stalkIdeal_bot])
  obtain ⟨u, hu⟩ := TauCeti.exists_units_smul_eq_of_finrank_eq_one hd (hne hI hi) (hne hJ hj)
  rw [← hi, ← hj, ← hu, Units.smul_def, L.zeroIdealSheaf_base_smul u.isUnit]

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
