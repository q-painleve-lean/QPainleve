/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Orthogonal
public import QPainleve.Algebra.Homology.DerivedCategory.Resolution.Orthogonal
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent
public import QPainleve.AlgebraicGeometry.Modules.Perfect.Bounded

/-! # Generation of perfect complexes by resolutions of coherent sheaves -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]

/-- Bounded coherent complexes are in the double orthogonal of a shift-stable
class as soon as its sheaves admit successive epimorphisms onto coherent sheaves. -/
theorem DCohBounded_le_leftOrthogonal_rightOrthogonal_of_epi
    (P : ObjectProperty (DerivedCategory X.Modules)) [P.IsStableUnderShift ℤ]
    (h : ∀ M : X.Modules, M.IsFinitePresentation → ∃ (B : X.Modules) (p : B ⟶ M),
      (kernel p).IsFinitePresentation ∧ Epi p ∧ P ((singleFunctor X.Modules 0).obj B)) :
    DCohBounded X ≤ P.rightOrthogonal.leftOrthogonal := by
  intro K hK
  obtain ⟨hc, hb⟩ := DCohBounded.mem_iff.mp hK
  exact leftOrthogonal_rightOrthogonal_of_bounded_of_epi (isFinitePresentation X) P h hb
    (DCoh.mem_iff.mp hc)

/-- Over a Noetherian scheme a small family of perfect complexes generates
all perfect complexes if its thick envelope provides epimorphisms onto all
coherent sheaves with coherent kernel. No bound on resolution lengths is needed. -/
theorem triangEnvelope_eq_isPerfect_of_epi [IsNoetherian X]
    {ι : Type*} [Nonempty ι] [_root_.Small.{u} ι] (B : ι → DerivedCategory X.Modules)
    (hB : ∀ i, isPerfect X (B i))
    (h : ∀ M : X.Modules, M.IsFinitePresentation → ∃ (N : X.Modules) (p : N ⟶ M),
      (kernel p).IsFinitePresentation ∧ Epi p ∧ (ofObj B).triangEnvelope
        ((singleFunctor X.Modules 0).obj N)) :
    (ofObj B).triangEnvelope = isPerfect X := by
  rw [triangEnvelope_eq_isPerfect_inf_leftOrthogonal_rightOrthogonal B hB, inf_eq_left]
  intro K hK
  refine DCohBounded_le_leftOrthogonal_rightOrthogonal_of_epi _ h K ?_
  have hb := bounded_of_isPerfect_of_isCompact_cohomologySupport hK
    (TopologicalSpace.NoetherianSpace.isCompact _)
  exact DCohBounded.mem_iff.mpr ⟨DCoh.of_isPerfect hK, hb.1, hb.2⟩

end AlgebraicGeometry.Scheme.Modules
