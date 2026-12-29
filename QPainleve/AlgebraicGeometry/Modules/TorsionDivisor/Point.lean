/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Scheme.PureDimensional

/-! # Detecting point sheaves by the divisor and Euler characteristic -/

public section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules)

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [M.IsQuasicoherent] [M.IsFiniteType]

variable [IrreducibleSpace X] [IsNoetherian X] (hX : topologicalKrullDim X = 2)
  (hM : genericPoint X ∉ M.stalkSupport)

include k in
/-- Finite support contributes no prime divisor in dimension at least two. -/
theorem torsionDivisor_eq_zero_of_finite_stalkSupport {d : ℕ}
    (hdimX : topologicalKrullDim X = d) (hd : 2 ≤ d) (h : M.stalkSupport.Finite) :
    M.torsionDivisor hM = 0 := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have hc : IsClosed M.stalkSupport := by
    simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using
      M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)
  have hs : M.stalkSupport ∩ closedPoints X = M.stalkSupport :=
    ((h.inter_of_left _).isClosed_of_subset_closedPoints
      Set.inter_subset_right).closure_eq.symm.trans
      (closure_inter_closedPoints hc)
  rw [torsionDivisor_eq_zero_iff]
  intro x hx
  have hdim := TauCeti.AlgebraicGeometry.ringKrullDim_stalk_eq_of_isPureDimensional_of_isClosed k
    ((TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (d := d)).mpr hdimX)
    (x := x) (show x ∈ M.stalkSupport ∩ closedPoints X from hs.symm ▸ hx).2
  rw [ringKrullDim_stalk_eq_coheight] at hdim
  exact WithBot.coe_le_coe.mp ((show (2 : WithBot ℕ∞) ≤ d by exact_mod_cast hd).trans hdim.ge)

include k hX in
/-- On an irreducible surface over a field, zero divisor is equivalent to finite
support. The dimension assumption rules out closed points of codimension one. -/
theorem torsionDivisor_eq_zero_iff_finite_stalkSupport :
    M.torsionDivisor hM = 0 ↔ M.stalkSupport.Finite := by
  constructor
  · apply M.finite_stalkSupport_of_torsionDivisor_eq_zero hM
    intro x
    exact WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hX.le)
  · exact M.torsionDivisor_eq_zero_of_finite_stalkSupport k hM hX le_rfl

include hX in
/-- A coherent torsion sheaf on an irreducible surface over a field is a line
on a rational point exactly when its divisor is zero and its Euler characteristic is one. -/
theorem graphLineProperty_iff_torsionDivisor_eq_zero_and_eulerCharBelow_eq_one (n : ℕ) :
    (X ↘ Spec (.of k)).graphLineProperty (Core.mk M) ↔
      M.torsionDivisor hM = 0 ∧ eulerCharBelow k X M (n + 1) = 1 := by
  rw [graphLineProperty_iff_finite_stalkSupport_and_eulerCharBelow_eq_one,
    torsionDivisor_eq_zero_iff_finite_stalkSupport k M hX]

end AlgebraicGeometry.Scheme.Modules
