/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.FunctionField
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.CharacterDivisor

/-!
# Orders of scaled toric characters along boundary divisors

A nonzero coefficient of the base ring has order zero along every ray divisor, so a scaled
character has the same order as the character itself.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i) [Nonempty Φ.cones]

local notation "X" => (Φ.finiteFanScheme R)
local notation "A[" σ "]" => CommRingCat.of (affineChartRing R Φ.lattice (Subtype.val σ))

/-- Multiplying a character by a nonzero coefficient preserves its order along a boundary ray. -/
theorem ord_rayGenericPoint_mul_character (ρ : Φ.Ray)
    (c : R) (hc : c ≠ 0) (m : N →+ ℤ) :
    (X).ord (algebraMap R (X).functionField c * Φ.functionFieldCharacter R (ofAdd m))
        (Φ.rayGenericPoint R ρ).val = m ρ.primitiveGenerator := by
  let σ := ρ.toCone
  let hσ := Φ.isToricCone σ.property
  let p := (rayChartPoint Φ.lattice hσ R (Ray.toPointedCone_toToricRay Φ ρ σ le_rfl)).val
  let j := Φ.affineChartι R σ
  let Y := Spec A[σ]
  let : IsLocallyNoetherian Y :=
    isLocallyNoetherian_Spec.mpr (hσ.isNoetherianRing_affineChartRing R Φ.lattice)
  let : IsDominant j := isDominant_of_isOpenImmersion j
  let a : A[σ] := algebraMap R A[σ] c
  let f : Γ(Y, ⊤) := (Scheme.ΓSpecIso A[σ]).inv a
  have hu : IsUnit (Y.presheaf.germ ⊤ p (TopologicalSpace.Opens.mem_top p) f) := by
    rw [← Y.mem_basicOpen_top, basicOpen_eq_of_affine]
    change a ∉ p.asIdeal
    rw [rayChartPoint_asIdeal]
    change AddMonoidAlgebra.single 0 c ∉ _
    simp [single_mem_rayChartIdeal_iff, hc]
  have hmap : j.functionFieldMap (algebraMap R (X).functionField c) =
      algebraMap (Y.presheaf.stalk p) Y.functionField
        (Y.presheaf.germ ⊤ p (TopologicalSpace.Opens.mem_top p) f) := by
    rw [j.functionFieldMap_algebraMap R, Scheme.Spec.algebraMap_functionField_base]
    exact (Y.algebraMap_germ_eq_germToFunctionField (TopologicalSpace.Opens.mem_top p) f).symm
  have hne : algebraMap R (X).functionField c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hmap
    exact (hu.map (algebraMap (Y.presheaf.stalk p) Y.functionField)).ne_zero hmap.symm
  have hord : (X).ord (algebraMap R (X).functionField c)
      (Φ.rayGenericPoint R ρ).val = 0 := by
    rw [coe_rayGenericPoint_eq_rayChartPoint,
      ← AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap j, hmap]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit hu
  rw [Scheme.ord_mul hne
      ((Φ.functionFieldCharacter R (ofAdd m)).ne_zero),
    hord, zero_add, ord_functionFieldCharacter_rayGenericPoint]

end TauCeti.Toric.Fan
