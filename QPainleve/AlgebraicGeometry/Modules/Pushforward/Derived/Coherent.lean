/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.TotalDirectImage
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.TStructure

/-! # Proper direct image of bounded coherent complexes -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The derived direct image of a coherent sheaf under a proper morphism has coherent
cohomology in every degree, for any placement of the sheaf. -/
theorem totalDirectImage_mem_DCoh_of_single [IsProper f] [IsLocallyNoetherian Y]
    (M : X.Modules) [M.IsFinitePresentation] {n : ℤ} :
    DCoh Y (f.totalDirectImage.obj ((singleFunctor _ n).obj M)) := by
  let P := (DCoh Y).inverseImage f.totalDirectImage
  refine P.prop_of_iso (((singleFunctors X.Modules).shiftIso (-n) n 0 (neg_add_cancel n)).app M)
    (P.le_shift (-n) ((singleFunctor X.Modules 0).obj M) ?_)
  let K := f.totalDirectImage.obj ((singleFunctor _ 0).obj M)
  apply DCoh.mem_iff.mpr
  rintro (q | q)
  · exact (isFinitePresentation Y).prop_of_iso ((f.totalDirectImageHomologyIso q).app M).symm
      (f.isFinitePresentation_higherDirectImage_of_isProper M q)
  · exact (isFinitePresentation Y).prop_of_isZero (isZero_of_isGE K 0 _ (Int.negSucc_lt_zero q))

/-- Proper direct image of a bounded coherent complex has coherent cohomology,
even when the target is not quasi-compact. -/
theorem totalDirectImage_mem_DCoh [IsProper f] [IsLocallyNoetherian Y]
    {K : DerivedCategory X.Modules} (hK : DCohBounded X K) :
    DCoh Y (f.totalDirectImage.obj K) := by
  let P := (DCoh Y).inverseImage f.totalDirectImage
  obtain ⟨hcoh, hb⟩ := DCohBounded.mem_iff.mp hK
  refine P.prop_of_bounded_of_homology (X := K) hb fun i ↦ ?_
  have := DCoh.mem_iff.mp hcoh i
  exact f.totalDirectImage_mem_DCoh_of_single ((homologyFunctor X.Modules i).obj K)

/-- Proper direct image preserves bounded coherent cohomology over a Noetherian base. -/
theorem totalDirectImage_mem_DCohBounded [IsProper f] [IsLocallyNoetherian Y] [CompactSpace Y]
    {K : DerivedCategory X.Modules} (hK : DCohBounded X K) :
    DCohBounded Y (f.totalDirectImage.obj K) := by
  refine DCohBounded.mem_iff.mpr ⟨f.totalDirectImage_mem_DCoh hK, ?_⟩
  let P := TStructure.t.bounded.inverseImage f.totalDirectImage
  obtain ⟨hcoh, hb⟩ := DCohBounded.mem_iff.mp hK
  refine P.prop_of_bounded_of_homology (X := K) hb fun i ↦ ?_
  let M := (homologyFunctor X.Modules i).obj K
  have : M.IsFinitePresentation := DCoh.mem_iff.mp hcoh i
  refine P.prop_of_iso (((singleFunctors X.Modules).shiftIso (-i) i 0 (neg_add_cancel i)).app M)
    (P.le_shift (-i) ((singleFunctor X.Modules 0).obj M) ?_)
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage
  refine ⟨⟨0, inferInstance⟩, N, (isLE_iff _ _).mpr ?_⟩
  intro j hj
  lift j to ℕ using (Int.natCast_nonneg N).trans hj.le
  exact IsZero.of_iso (hN M j (by exact_mod_cast hj.le))
    ((f.totalDirectImageHomologyIso j).app M)

end AlgebraicGeometry.Scheme.Hom
