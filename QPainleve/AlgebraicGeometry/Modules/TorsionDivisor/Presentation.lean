/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
import TauCeti.RingTheory.FittingIdeal.Length

/-!
# Local presentations of a torsion divisor

The zeroth Fitting ideal records the multiplicity at a DVR stalk, without
a choice of presentation. A square presentation computes the same coefficient
by the order of its determinant, even at a singular codimension-one point.
-/

public section

universe u

open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- Fitting ideals commute with passage to the stalk. -/
theorem stalkIdeal_fittingIdeal (x : X) (k : ℕ) :
    (M.fittingIdeal (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property) k).stalkIdeal x =
      TauCeti.fittingIdeal (X.presheaf.stalk x) (M.presheaf.stalk x) k := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  rw [IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, fittingIdeal_ideal]
  let y : U := ⟨x, hxU⟩
  let := X.presheaf.algebra_section_stalk y
  let := M.moduleSectionStalk y
  let := M.isScalarTower_sectionStalk y
  have := M.finite_sections_of_isAffineOpen U hU
  exact ((M.isBaseChange_germₗ y hU).fittingIdeal_eq_map k).symm

section

variable [IrreducibleSpace X] [IsNoetherian X] (hM : genericPoint X ∉ M.stalkSupport)

/-- At a discrete valuation stalk, the zeroth Fitting ideal is the power
of the maximal ideal specified by the divisor. -/
theorem stalkIdeal_fittingIdeal_zero_eq_pow (p : CodimensionOnePoint X)
    [IsDomain (X.presheaf.stalk (p : X))] [IsDiscreteValuationRing (X.presheaf.stalk (p : X))] :
    (M.fittingIdeal (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property) 0).stalkIdeal p =
      IsLocalRing.maximalIdeal (X.presheaf.stalk (p : X)) ^
        (WeilDivisor.coeff (M.torsionDivisor hM) p).toNat := by
  rw [stalkIdeal_fittingIdeal, coeff_torsionDivisor, Int.toNat_natCast]
  exact TauCeti.fittingIdeal_zero_eq_maximalIdeal_pow_of_length_eq
    (ENat.natCast_toNat (M.length_stalk_ne_top_of_genericPoint_notMem hM p)).symm

/-- At a DVR stalk a decomposition into cyclic modules may be chosen
with nondecreasing exponents adding to the coefficient of the divisor.
The size may be prescribed, padding with trivial factors if necessary. -/
theorem exists_stalk_equiv_pi_quotient_pow_of_spanFinrank_le (p : CodimensionOnePoint X)
    [IsDomain (X.presheaf.stalk (p : X))] [IsDiscreteValuationRing (X.presheaf.stalk (p : X))]
    {n : ℕ} (hn : (⊤ : Submodule (X.presheaf.stalk p) (M.presheaf.stalk p)).spanFinrank ≤ n) :
    ∃ d : Fin n → ℕ, Monotone d ∧
      Nonempty (M.presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
        ∀ i, X.presheaf.stalk p ⧸ IsLocalRing.maximalIdeal (X.presheaf.stalk (p : X)) ^ d i) ∧
      WeilDivisor.coeff (M.torsionDivisor hM) p = (∑ i, d i : ℕ) := by
  have hlen := Module.length_ne_top_iff.mp (M.length_stalk_ne_top_of_genericPoint_notMem hM p)
  obtain ⟨d, hd, ⟨e⟩⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_monotone_linearEquiv_pi_quotient_pow hlen hn
  refine ⟨d, hd, ⟨e⟩, ?_⟩
  rw [coeff_torsionDivisor, e.length_eq,
    TauCeti.IsDiscreteValuationRing.length_pi_quotient_pow_maximalIdeal, ENat.toNat_natCast]

end

variable [IsIntegral X] (hM : genericPoint X ∉ M.stalkSupport)

include hM in
/-- Every square presentation of a torsion sheaf at a point of an integral
scheme has nonzero determinant. -/
theorem det_ne_zero_of_stalk_presentation (x : X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (X.presheaf.stalk x))
    (e : M.presheaf.stalk x ≃ₗ[X.presheaf.stalk x]
      ((ι → X.presheaf.stalk x) ⧸ LinearMap.range A.mulVecLin)) :
    A.det ≠ 0 := by
  rw [Ne, ← Ideal.span_singleton_eq_bot, ← A.fittingIdeal_coker_zero_eq_span_det,
    ← TauCeti.fittingIdeal_congr e, ← stalkIdeal_fittingIdeal, IdealSheafData.stalkIdeal_eq_bot_iff]
  intro h
  rw [stalkSupport_eq_fittingIdeal, h, IdealSheafData.support_bot] at hM
  exact hM trivial

/-- At a prime divisor, the determinant of any square presentation is a
local equation with the prescribed order of vanishing. -/
theorem coeff_torsionDivisor_eq_ord_det [IsNoetherian X] (p : CodimensionOnePoint X)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (X.presheaf.stalk (p : X)))
    (e : M.presheaf.stalk p ≃ₗ[X.presheaf.stalk (p : X)]
      ((ι → X.presheaf.stalk (p : X)) ⧸ LinearMap.range A.mulVecLin)) :
    WeilDivisor.coeff (M.torsionDivisor hM) p =
      X.ord (algebraMap (X.presheaf.stalk (p : X)) X.functionField A.det) p := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk (p : X)) := krullDimLE_of_coheight_le p.property.le
  rw [coeff_torsionDivisor, e.length_eq, TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk
    p.property, A.length_quotient_range_mulVecLin_eq_ord_det
      (M.det_ne_zero_of_stalk_presentation hM p A e)]

end AlgebraicGeometry.Scheme.Modules
