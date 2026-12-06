/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.RegularPair
public import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
public import TauCeti.AlgebraicGeometry.Blowup.ExceptionalDivisor
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.Multiplicity
public import TauCeti.AlgebraicGeometry.CartierDivisor.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import Mathlib.AlgebraicGeometry.FunctionField
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Multiplicity
import QPainleve.AlgebraicGeometry.CartierDivisor.Support
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.RingTheory.Ideal.AffineBlowup.StrictTransform
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Subtraction
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.RingTheory.Regular.AssociatedGraded

/-!
# Total and strict transforms of divisors

On an order-one affine chart the total-transform ideal of a hypersurface is its
strict-transform ideal times the exceptional ideal to the order of the local equation.
The comparison uses Tau Ceti's schematic closure theorem for the strict-transform morphism
([The Stacks Project, Tag 080E](https://stacks.math.columbia.edu/tag/080E)).
For the blowup of a regular closed point of local dimension two, the chart formulas
give a global equality with exceptional exponent equal to the stalk order.
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X} [IsLocallyNoetherian X]
  [IsRegularLocalRing (X.presheaf.stalk p)] {D : X.IdealSheafData}

local notation "Iₚ" => vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)
local notation "B" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => Scheme.IdealSheafData.comap Iₚ π
local notation "hE" => isEffectiveCartier_comap_blowupToBase Iₚ
local notation "S" => Scheme.Hom.ker (blowupMap Iₚ D.subschemeι)
local notation "m" => ENat.toNat (D.stalkOrder p)

/-- Removing the exceptional power of the exact multiplicity from the total transform
gives the ideal of the scheme-theoretic strict transform. -/
theorem IsEffectiveCartier.comap_blowupToBase_colon_eq_strictTransform
    (hD : D.IsEffectiveCartier) (hp : IsClosed ({p} : Set X)) :
    (D.comap π).colon (E ^ m) = S := by
  have hsplit : D.comap π = S * E ^ m :=
    (hD.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp).trans (mul_comm _ _)
  rw [hsplit, (TauCeti.isEffectiveCartier_pow hE m).mul_colon_cancel_right]


/-- The total transform of an effective Cartier divisor under the blowup of a regular
closed point of local dimension two is the strict transform plus the stalk order
times the exceptional divisor. The strict transform is effective Cartier and its
support omits every codimension-one point of the exceptional divisor. -/
theorem IsEffectiveCartier.exists_strictTransform_cartierDivisor [IsIntegral B]
    (hD : D.IsEffectiveCartier) (hp : IsClosed ({p} : Set X))
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (hT : (D.comap π).IsEffectiveCartier) :
    ∃ hS : (S).IsEffectiveCartier,
      hT.toCartierDivisor = hS.toCartierDivisor + m • (hE).toCartierDivisor ∧
        ∀ x : CodimensionOnePoint B, (x : B) ∈ (E).support → (x : B) ∉ (S).support := by
  let hF := TauCeti.isEffectiveCartier_pow hE m
  have hsplit : D.comap π = S * E ^ m :=
    (hD.comap_blowupToBase_eq_pow_mul_ker_blowupMap_of_isClosed hp).trans (mul_comm _ _)
  let hS : (S).IsEffectiveCartier := ((hsplit.trans (mul_comm _ _)) ▸ hT).of_mul_right
  refine ⟨hS, ?_, ?_⟩
  · calc
      _ = (TauCeti.isEffectiveCartier_mul hS hF).toCartierDivisor :=
        (hT.toCartierDivisor_eq_iff _).mpr hsplit
      _ = _ := by rw [toCartierDivisor_mul hS hF, toCartierDivisor_pow]
  · have hm : (m : ℕ∞) = D.stalkOrder p := by
      exact ENat.natCast_toNat (hD.stalkOrder_lt_top p).ne
    have hP : Iₚ = (X.fromSpecResidueField p).ker :=
      (X.ker_fromSpecResidueField_eq_vanishingIdeal p).symm
    rw [← hD.comap_blowupToBase_colon_eq_strictTransform hp, hP]
    exact fun x hx ↦ notMem_support_colon_exceptional_of_mem_exceptional p hp hdim D m hm.symm x hx

end AlgebraicGeometry.Scheme.IdealSheafData
