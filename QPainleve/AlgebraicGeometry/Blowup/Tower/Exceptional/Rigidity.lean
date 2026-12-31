/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Total
public import QPainleve.AlgebraicGeometry.Blowup.Tower.GlobalSections
import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres.Basic
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Rigidity

/-! # Rigidity of total exceptional divisors -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open LineBundleClass

universe u

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

variable [PerfectField k] [smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    {n : ℕ} {T : BlowupTower X n Y} [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]

include smooth in
/-- Each total exceptional class has just one effective representative. -/
theorem eq_totalExceptional_of_mk_eq
    (ht : IsClosedPointTower X T)
    (h₀ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (i : Fin n) {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hc : (mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass i) :
    I = (T.totalExceptional i).val := by
  refine hI.eq_of_mk_eq_of_finrank_eq_one k (T.totalExceptional i).property
    (inv_injective (hc.trans ?_)) ?_
  · rw [inv_mk, mk_dual_totalExceptional]
  have : Nonempty X := ⟨ht.baseCenter i⟩
  obtain ⟨e⟩ := ht.nonempty_cohomologyZeroLinearEquiv_picardHom k (InvertibleSheaf.trivial X)
    (Pi.single i 1) (fun j ↦ by simp [Pi.single_apply]; split <;> simp)
    (T.totalExceptional i).property.toInvertibleSheaf.dual
    (by rw [mk_dual_totalExceptional, mk_trivial, ofMul_one, picardHom_apply_single,
      toMul_ofMul])
  exact ((e.trans (Scheme.Modules.cohomologyZeroBaseLinearEquiv k Y _)).finrank_eq.symm).trans
    (finrank_cohomology_zero_trivial_eq_one_of_surjective k h₀)

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
