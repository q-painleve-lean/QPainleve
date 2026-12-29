/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.FiberRank
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-! # The open locus of a local generator bound -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- Outside the support every generator bound holds. -/
theorem mem_stalkSupport_of_notMem_fiberRankLELocus {x : X} {n : ℕ}
    (h : x ∉ M.fiberRankLELocus n) : x ∈ M.stalkSupport := by
  rw [stalkSupport_eq_fittingIdeal]
  have h₀ := mt (fun hx : x ∈ M.fiberRankLELocus 0 ↦
    M.fiberRankLELocus_monotone (Nat.zero_le n) hx) h
  rw [fiberRankLELocus_def] at h₀
  exact not_not.mp h₀

/-- On a field the Fitting condition is the dimension bound on sections. -/
theorem fittingIdeal_field_eq_top_iff {K : Type u} [Field K]
    (N : (Spec (.of K)).Modules) [N.IsQuasicoherent] [N.IsFiniteType] (n : ℕ) :
    N.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ ↔
      Module.finrank K (moduleSpecΓFunctor.obj N) ≤ n := by
  rw [fittingIdeal_Spec]
  rw [← IdealSheafData.ofIdealSpec_top (R := .of K),
    IdealSheafData.ofIdealSpec_injective.eq_iff]
  have : Module.Finite K (moduleSpecΓFunctor.obj N) := N.finite_moduleSpecΓ
  exact TauCeti.fittingIdeal_eq_top_iff_finrank_le (R := K) (F := (moduleSpecΓFunctor.obj N))

/-- No algebraic closure hypothesis is needed to evaluate this locus. -/
theorem range_subset_fiberRankLELocus_iff_finrank {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ X) (n : ℕ) :
    Set.range x ⊆ M.fiberRankLELocus n ↔
      Module.finrank K (moduleSpecΓFunctor.obj ((pullback x).obj M)) ≤ n :=
  (M.range_subset_fiberRankLELocus_iff_fittingIdeal_eq_top x n).trans
    (fittingIdeal_field_eq_top_iff _ n)

/-- Membership is detected by the dimension of the fibre over the residue field. -/
theorem mem_fiberRankLELocus_iff_finrank (x : X) (n : ℕ) :
    x ∈ M.fiberRankLELocus n ↔
      Module.finrank (X.residueField x)
        (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj M)) ≤ n := by
  rw [← M.range_subset_fiberRankLELocus_iff_finrank, Scheme.range_fromSpecResidueField,
    Set.singleton_subset_iff]
  rfl

end AlgebraicGeometry.Scheme.Modules
