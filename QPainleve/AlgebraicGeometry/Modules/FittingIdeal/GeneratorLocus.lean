/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! # The open locus of a local generator bound -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

/-- Points at which at most n generators are needed. -/
def generatorLocus (n : ℕ) : X.Opens :=
  (M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n).support.compl

theorem generatorLocus_def (n : ℕ) :
    M.generatorLocus n =
      (M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property)
        n).support.compl := by rfl

/-- A global bound on local generators means the Fitting ideal is the unit ideal. -/
theorem generatorLocus_eq_top_iff_fittingIdeal_eq_top (n : ℕ) :
    M.generatorLocus n = ⊤ ↔
      M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ := by
  rw [generatorLocus_def, ← IdealSheafData.support_eq_bot_iff]
  rw [← TopologicalSpace.Opens.coe_eq_univ, ← TopologicalSpace.Closeds.coe_eq_empty]
  exact Set.compl_univ_iff

/-- The generator bound depends only on the isomorphism class. -/
theorem generatorLocus_congr {M N : X.Modules} [M.IsQuasicoherent] [M.IsFiniteType]
    [N.IsQuasicoherent] [N.IsFiniteType] (e : M ≅ N) (n : ℕ) :
    M.generatorLocus n = N.generatorLocus n := by
  rw [generatorLocus_def, generatorLocus_def]
  exact congrArg (fun I : X.IdealSheafData ↦ I.support.compl)
    (fittingIdeal_congr (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) e n)

/-- Outside the support every generator bound holds. -/
theorem mem_stalkSupport_of_notMem_generatorLocus {x : X} {n : ℕ}
    (h : x ∉ M.generatorLocus n) : x ∈ M.stalkSupport := by
  rw [stalkSupport_eq_fittingIdeal]
  apply IdealSheafData.support_antitone (M.fittingIdeal_monotone _ (Nat.zero_le n))
  rw [generatorLocus_def] at h
  exact not_not.mp h

/-- The generator locus commutes with arbitrary base change. -/
@[simp] theorem generatorLocus_pullback (p : Y ⟶ X) (n : ℕ) :
    ((pullback p).obj M).generatorLocus n = p ⁻¹ᵁ M.generatorLocus n := by
  rw [generatorLocus_def, generatorLocus_def, fittingIdeal_pullback,
    IdealSheafData.compl_support_comap]

/-- On an arbitrary test scheme the generator bound is detected by
the corresponding Fitting ideal. -/
theorem range_subset_generatorLocus_iff (p : Y ⟶ X) (n : ℕ) :
    Set.range p ⊆ M.generatorLocus n ↔
      ((pullback p).obj M).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ := by
  rw [← generatorLocus_eq_top_iff_fittingIdeal_eq_top, generatorLocus_pullback,
    Scheme.Hom.preimage_eq_top_iff_range_subset]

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
theorem range_subset_generatorLocus_iff_finrank {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ X) (n : ℕ) :
    Set.range x ⊆ M.generatorLocus n ↔
      Module.finrank K (moduleSpecΓFunctor.obj ((pullback x).obj M)) ≤ n :=
  (M.range_subset_generatorLocus_iff x n).trans (fittingIdeal_field_eq_top_iff _ n)

/-- Membership is detected by the dimension of the fibre over the residue field. -/
theorem mem_generatorLocus_iff (x : X) (n : ℕ) :
    x ∈ M.generatorLocus n ↔
      Module.finrank (X.residueField x)
        (moduleSpecΓFunctor.obj ((pullback (X.fromSpecResidueField x)).obj M)) ≤ n := by
  rw [← M.range_subset_generatorLocus_iff_finrank, Scheme.range_fromSpecResidueField,
    Set.singleton_subset_iff]
  rfl

/-- Geometric points suffice to test a generator bound on an arbitrary base. -/
theorem generatorLocus_eq_top_iff (n : ℕ) :
    M.generatorLocus n = ⊤ ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ X),
        Module.finrank K (moduleSpecΓFunctor.obj ((pullback x).obj M)) ≤ n := by
  refine ⟨fun h K _ _ x ↦ (M.range_subset_generatorLocus_iff_finrank x n).mp ?_, fun h ↦ ?_⟩
  · rw [h]
    exact Set.subset_univ _
  · refine top_le_iff.mp fun y _ ↦ ?_
    exact (M.range_subset_generatorLocus_iff_finrank (X.fromSpecAlgebraicClosure y) n).mpr
      (h _) ⟨default, Scheme.fromSpecAlgebraicClosure_apply _ _ _⟩

end AlgebraicGeometry.Scheme.Modules
