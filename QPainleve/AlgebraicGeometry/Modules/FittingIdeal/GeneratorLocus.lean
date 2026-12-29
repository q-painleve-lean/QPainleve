/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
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

/-- The generator locus commutes with arbitrary base change. -/
theorem generatorLocus_pullback (p : Y ⟶ X) (n : ℕ) :
    ((pullback p).obj M).generatorLocus n = p ⁻¹ᵁ M.generatorLocus n := by
  rw [generatorLocus_def, generatorLocus_def, fittingIdeal_pullback,
    IdealSheafData.compl_support_comap]

/-- On an arbitrary test scheme the generator bound is detected by
the corresponding Fitting ideal. -/
theorem range_subset_generatorLocus_iff (p : Y ⟶ X) (n : ℕ) :
    Set.range p ⊆ M.generatorLocus n ↔
      ((pullback p).obj M).fittingIdeal
        (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n = ⊤ := by
  rw [generatorLocus_def, fittingIdeal_pullback, IdealSheafData.comap_eq_top_iff,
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
