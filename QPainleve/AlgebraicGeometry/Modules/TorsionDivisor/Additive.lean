/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.CoherentTorsion
public import TauCeti.CategoryTheory.ObjectProperty.AdditiveFunction

/-! # The additive divisor invariant on coherent torsion sheaves -/

public noncomputable section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]

/-- Extend the cycle by zero off the subcategory of coherent torsion sheaves
to use `ObjectProperty.IsAdditiveOn`. -/
def torsionDivisorOrZero (M : X.Modules) : SchemeWeilDivisor X := by
  classical
  exact if h : coherentTorsion X M then
    letI := (coherentTorsion_iff.mp h).1
    letI := (coherentTorsion_iff.mp h).2.1
    M.torsionDivisor (coherentTorsion_iff.mp h).2.2
  else 0

@[simp] theorem torsionDivisorOrZero_eq {M : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : genericPoint X ∉ M.stalkSupport) :
    M.torsionDivisorOrZero = M.torsionDivisor hM := by
  unfold torsionDivisorOrZero
  rw [dite_eq_left (coherentTorsion_iff.mpr ⟨inferInstance, inferInstance, hM⟩)]

/-- The extension vanishes outside the coherent torsion subcategory. -/
@[simp] theorem torsionDivisorOrZero_eq_zero {M : X.Modules} (h : ¬ coherentTorsion X M) :
    M.torsionDivisorOrZero = 0 := by
  simp [torsionDivisorOrZero, h]

theorem isAdditiveOn_torsionDivisorOrZero :
    (coherentTorsion X).IsAdditiveOn torsionDivisorOrZero := by
  rw [ObjectProperty.isAdditiveOn_iff]
  intro S hs h₁ h₂ h₃
  obtain ⟨_, _, h₁⟩ := coherentTorsion_iff.mp h₁
  obtain ⟨_, _, h₂⟩ := coherentTorsion_iff.mp h₂
  obtain ⟨_, _, h₃⟩ := coherentTorsion_iff.mp h₃
  rw [torsionDivisorOrZero_eq h₂, torsionDivisorOrZero_eq h₁, torsionDivisorOrZero_eq h₃]
  exact torsionDivisor_eq_add_of_shortExact hs h₂

@[simp] theorem torsionDivisorOrZero_eq_zero_of_isZero {M : X.Modules} (h : IsZero M) :
    M.torsionDivisorOrZero = 0 :=
  isAdditiveOn_torsionDivisorOrZero.eq_zero_of_isZero h

/-- The zero extension respects isomorphisms of arbitrary sheaves. -/
theorem torsionDivisorOrZero_eq_of_iso {M N : X.Modules} (e : M ≅ N) :
    M.torsionDivisorOrZero = N.torsionDivisorOrZero := by
  by_cases h : coherentTorsion X M
  · exact isAdditiveOn_torsionDivisorOrZero.eq_of_iso e h
  · rw [torsionDivisorOrZero_eq_zero h,
      torsionDivisorOrZero_eq_zero (mt ((coherentTorsion X).prop_of_iso e.symm) h)]

end AlgebraicGeometry.Scheme.Modules
