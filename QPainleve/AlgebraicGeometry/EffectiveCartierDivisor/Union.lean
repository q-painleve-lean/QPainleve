/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint

/-!
# Unions with effective Cartier divisors

When a divisor restricts to an effective Cartier divisor on a closed subscheme,
the product of their ideal sheaves defines their scheme-theoretic union.
-/

public section

open TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I J : X.IdealSheafData}

/-- An effective Cartier divisor restricts to an effective Cartier divisor on any
integral closed subscheme that it does not contain. -/
theorem IsEffectiveCartier.comap_subschemeι_of_not_le (hJ : J.IsEffectiveCartier)
    [IsIntegral I.subscheme] (h : ¬ J ≤ I) : (J.comap I.subschemeι).IsEffectiveCartier :=
  hJ.comap_of_isIntegral I.subschemeι (mt (I.le_iff_subschemeι_genericPoint_mem_support J).mpr h)

/-- The product ideal defines the scheme-theoretic union when the divisor remains
Cartier on the closed subscheme. -/
theorem IsEffectiveCartier.mul_eq_inf_of_comap (hJ : J.IsEffectiveCartier)
    (h : (J.comap I.subschemeι).IsEffectiveCartier) : I * J = I ⊓ J := by
  choose U hxU a hUa using hJ.locallyPrincipal
  refine ext_of_iSup_eq_top U (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x ↦ ?_
  rw [ideal_mul, Pi.mul_apply, ideal_inf, Pi.inf_apply, hUa x]
  refine le_antisymm Ideal.mul_le_inf ?_
  let V : I.subscheme.affineOpens :=
    ⟨I.subschemeι ⁻¹ᵁ (U x).val, (U x).property.preimage I.subschemeι⟩
  let f := (I.subschemeι.app (U x).val).hom
  have he : (J.comap I.subschemeι).ideal V = Ideal.span {f (a x)} := by
    rw [ideal_comap_of_le J I.subschemeι (U x) V le_rfl, hUa x, Ideal.map_span,
      Set.image_singleton, Scheme.Hom.appLE_eq_app]
  have hr := h.isSMulRegular_of_ideal_eq_span_singleton he
  intro b hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb.2
  have hc : c ∈ I.ideal (U x) := by
    have hbc : a x * c ∈ I.ideal (U x) := hb.1
    rw [← I.ker_subschemeι_app, RingHom.mem_ker] at hbc ⊢
    rw [map_mul] at hbc
    exact hr (by simpa only [smul_eq_mul, mul_zero] using hbc)
  rw [mul_comm (a x)]
  exact Ideal.mul_mem_mul hc (Ideal.subset_span (Set.mem_singleton _))

end AlgebraicGeometry.Scheme.IdealSheafData
