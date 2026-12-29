/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CoherentTorsion
public import TauCeti.Algebra.Homology.DerivedCategory.Homology.In
public import TauCeti.AlgebraicGeometry.Modules.Derived.DCoh

/-! # Bounded complexes with coherent torsion cohomology -/

public section

universe w u

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry.Coherent

namespace AlgebraicGeometry.Scheme.Modules

/-- Bounded complexes with coherent torsion cohomology are bounded coherent. -/
theorem mem_DCohBounded_of_homologyIn_coherentTorsion {X : Scheme.{u}} [IrreducibleSpace X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : homologyIn (coherentTorsion X) K) (hb : TStructure.t.bounded K) :
    DCohBounded X K := by
  refine DCohBounded.mem_iff.mpr ⟨DCoh.mem_iff.mpr fun i ↦ ?_, hb⟩
  exact coherentTorsion_le_isFinitePresentation X _ ((homologyIn_iff K).mp hK i)

end AlgebraicGeometry.Scheme.Modules
