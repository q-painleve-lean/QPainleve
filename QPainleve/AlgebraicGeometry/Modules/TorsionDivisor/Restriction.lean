/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Length
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.OpenImmersion
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Additive
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class

/-! # Restriction of torsion cycles and their classes -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

section Cycle

variable [IrreducibleSpace X] [IrreducibleSpace U]

variable [IsNoetherian X]

/-- The torsion cycle restricts with its generic lengths, including multiplicities. -/
@[simp]
theorem torsionDivisor_pullback (hM : genericPoint U ∉ ((pullback j).obj M).stalkSupport) :
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    ((pullback j).obj M).torsionDivisor hM =
      WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)
        (M.torsionDivisor (mt (genericPoint_mem_stalkSupport_pullback_iff j M).mpr hM)) := by
  have : IsNoetherian U := isNoetherian_of_finiteType j
  apply WeilDivisor.ext
  intro p
  rw [WeilDivisor.coeff_pullback, coeff_torsionDivisor, coeff_torsionDivisor,
    CodimensionOnePoint.coe_mapOfIsOpenImmersion, length_stalk_pullback_of_isIso_stalkMap]

/-- The extension of the cycle by zero also restricts for coherent sheaves
of positive generic rank, since the rank cannot drop on a nonempty open. -/
@[simp]
theorem torsionDivisorOrZero_pullback :
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    ((pullback j).obj M).torsionDivisorOrZero =
      WeilDivisor.pullback (CodimensionOnePoint.mapOfIsOpenImmersion_injective j)
        M.torsionDivisorOrZero := by
  have : IsNoetherian U := isNoetherian_of_finiteType j
  by_cases h : genericPoint X ∈ M.stalkSupport
  · have hs : ¬coherentTorsion X M := fun hm ↦ (coherentTorsion_iff.mp hm).2.2 h
    have hu : ¬coherentTorsion U ((pullback j).obj M) := fun hm ↦
      (coherentTorsion_iff.mp hm).2.2 ((genericPoint_mem_stalkSupport_pullback_iff j M).mpr h)
    rw [torsionDivisorOrZero_eq_zero hs, torsionDivisorOrZero_eq_zero hu, map_zero]
  · rw [torsionDivisorOrZero_eq h, torsionDivisorOrZero_eq
      (mt (genericPoint_mem_stalkSupport_pullback_iff j M).mp h), torsionDivisor_pullback]

end Cycle

variable [IsIntegral X] [IsNoetherian X] [Nonempty U]
  [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- Restriction of the line bundle class of a torsion sheaf. -/
@[simp]
theorem torsionClass_pullback (hM : letI : IsIntegral U := isIntegral_of_isOpenImmersion j
    genericPoint U ∉ ((pullback j).obj M).stalkSupport) :
    letI : IsIntegral U := isIntegral_of_isOpenImmersion j
    letI : IsNoetherian U := isNoetherian_of_finiteType j
    letI := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
    ((pullback j).obj M).torsionClass hM =
      Additive.ofMul (LineBundleClass.pullback j
        (M.torsionClass (mt (genericPoint_mem_stalkSupport_pullback_iff j M).mpr hM)).toMul) := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : IsNoetherian U := isNoetherian_of_finiteType j
  have := j.uniqueFactorizationMonoid_stalk_of_isOpenImmersion
  rw [torsionClass_def, torsionClass_def, torsionDivisor_pullback,
    LineBundleClass.pullback_weilToLineBundleClassHom]

end AlgebraicGeometry.Scheme.Modules
