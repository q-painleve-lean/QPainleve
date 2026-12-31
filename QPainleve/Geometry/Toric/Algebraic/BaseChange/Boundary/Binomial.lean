/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.CharacterDivisor

import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.Geometry.Toric.Algebraic.BaseChange.CharacterDivisor

/-!
# Orders of character binomials at toric boundary points

A nontrivial character of order zero cannot cancel a nonzero constant at the generic
point of a toric boundary divisor. This gives the minimum formula for the binomial
in the boundary tropicalization of a cluster mutation, as in Gross, Hacking and Keel,
*Birational geometry of cluster algebras*, (1.4).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra Multiplicative

namespace TauCeti.Toric

universe u

variable (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

omit [IsDomain A] [IsNoetherianRing A] in
/-- A binomial with nonzero constant coefficient and nontrivial exponent does not lie in
any ray ideal. -/
theorem single_add_single_notMem_rayChartIdeal {σ : PointedCone ℝ V}
    (hi : IsIntegralLattice i) (hσ : IsToricCone i σ)
    (ρ : ToricRay σ) {m : dualSemigroup hi σ} (hm : m ≠ 0) {a : A} (ha : a ≠ 0) (c : A) :
    single 0 a + single m c ∉ rayChartIdeal hi hσ A ρ := by
  intro hf
  classical
  have hcoeff := (mem_rayChartIdeal_iff hi hσ A ρ _).mp hf 0 (by simp)
  exact ha (by simpa [hm, Finsupp.single_apply] using hcoeff)

namespace Fan

variable (Φ : Fan i) [Nonempty Φ.cones]

local notation "X₀" => Φ.finiteFanScheme A
local notation "K" => Scheme.functionField X₀
local notation "C" => algebraMap A K

private theorem ord_add_mul_character_nonneg (ρ : Φ.Ray)
    {a : A} (ha : a ≠ 0) (c : A) {m : N →+ ℤ} (hm : m ≠ 0)
    (hpos : 0 ≤ m ρ.primitiveGenerator) :
    (X₀).ord (C a + C c * Φ.functionFieldCharacter A (ofAdd m))
      (Φ.rayGenericPoint A ρ).val = 0 := by
  classical
  let σ := ρ.toCone
  let hσ := Φ.isToricCone σ.property
  let r := Ray.toToricRay Φ ρ σ le_rfl
  let x := rayChartPoint Φ.lattice hσ A (Ray.toPointedCone_toToricRay Φ ρ σ le_rfl)
  let R := CommRingCat.of (affineChartRing A Φ.lattice σ.val)
  let X := Spec R
  let b : dualSemigroup Φ.lattice σ.val := ⟨m, by
    rw [Ray.toCone_eq_hull_primitiveGenerator ρ, ← Set.image_singleton,
      mem_dualSemigroup_hull_image]
    simpa using hpos⟩
  let f : R := algebraMap A R a + algebraMap A R c * single b 1
  let s := (Scheme.ΓSpecIso R).inv f
  let j := Φ.affineChartι A σ
  have hb : b ≠ 0 := fun h ↦ hm (congrArg Subtype.val h)
  have heq : f = single 0 a + single b c := by
    dsimp only [f]
    rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  have hf : f ∉ x.val.asIdeal := by
    rw [heq, rayChartPoint_asIdeal]
    exact single_add_single_notMem_rayChartIdeal A Φ.lattice hσ r hb ha c
  have hpull : j.functionFieldMap (C a + C c * Φ.functionFieldCharacter A (ofAdd m)) =
      X.germToFunctionField ⊤ s := by
    rw [map_add, map_mul, j.functionFieldMap_algebraMap A, j.functionFieldMap_algebraMap A,
      Φ.functionFieldMap_affineChartι_functionFieldCharacter A σ b,
      Scheme.Spec.algebraMap_functionField_base,
      Scheme.Spec.algebraMap_functionField_base]
    let : Algebra R X.functionField := instAlgebraCarrierFunctionFieldSpec R
    -- Identify the chart functions with the corresponding sections of `Spec R`.
    simp only [s, f, map_add, map_mul, ConcreteCategory.comp_apply]
    rfl
  have := hσ.isNoetherianRing_affineChartRing A Φ.lattice
  rw [coe_rayGenericPoint_eq_rayChartPoint,
    ← AlgebraicGeometry.Scheme.Hom.ord_functionFieldMap_of_isIso_stalkMap, hpull]
  have hmem : x.val ∈ X.basicOpen s := by
    rw [basicOpen_eq_of_affine]
    exact hf
  exact X.ord_eq_zero_of_mem_basicOpen ⟨x.val, trivial⟩ hmem

/-- A nontrivial character cannot cancel the constant term of a binomial at a boundary ray.
The binomial is nonzero, and its order is the minimum of zero and the character's order. -/
theorem ord_rayGenericPoint_one_add_mul_character (ρ : Φ.Ray)
    (c : A) (hc : c ≠ 0) {m : N →+ ℤ} (hm : m ≠ 0) :
    1 + C c * Φ.functionFieldCharacter A (ofAdd m) ≠ 0 ∧
      (X₀).ord (1 + C c * Φ.functionFieldCharacter A (ofAdd m))
        (Φ.rayGenericPoint A ρ).val = min 0 (m ρ.primitiveGenerator) := by
  have hne := Φ.one_add_mul_functionFieldCharacter_ne_zero A c hm
  refine ⟨hne, ?_⟩
  by_cases hpos : 0 ≤ m ρ.primitiveGenerator
  · simpa only [map_one, min_eq_left hpos] using
      Φ.ord_add_mul_character_nonneg A ρ one_ne_zero c hm hpos
  · have hneg : m ρ.primitiveGenerator < 0 := lt_of_not_ge hpos
    have ho := Φ.ord_add_mul_character_nonneg A ρ hc 1 (neg_ne_zero.mpr hm)
      (by simpa using hneg.le)
    rw [map_one, one_mul] at ho
    let f : (Φ.finiteFanScheme A).functionField := Φ.functionFieldCharacter A (ofAdd m)
    have hf : f ≠ 0 := (Φ.functionFieldCharacter A (ofAdd m)).ne_zero
    have heq : 1 + C c * f = f * (C c + Φ.functionFieldCharacter A (ofAdd (-m))) := by
      rw [ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]
      change 1 + C c * f = f * (C c + f⁻¹)
      rw [mul_add, mul_inv_cancel₀ hf, mul_comm (C c), add_comm]
    have hg : C c + Φ.functionFieldCharacter A (ofAdd (-m)) ≠ 0 :=
      (mul_ne_zero_iff.mp (heq ▸ hne)).2
    change (X₀).ord (1 + C c * f) _ = _
    rw [heq, Scheme.ord_mul hf hg, ho, add_zero, Φ.ord_functionFieldCharacter_rayGenericPoint A,
      min_eq_right hneg.le]

end Fan

end TauCeti.Toric
