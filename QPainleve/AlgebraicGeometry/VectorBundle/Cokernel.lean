/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Retract

/-! # Cokernels of split inclusions into vector bundles -/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme}

/-- A split subobject of a vector bundle has locally free quotient. -/
theorem isFiniteLocallyFree_cokernel_of_retraction
    (E : FiniteLocallyFreeSheaf X) {A : X.Modules} (i : A ⟶ E.obj)
    {r : E.obj ⟶ A} (hr : i ≫ r = 𝟙 _) :
    isFiniteLocallyFree X (cokernel i) := by
  have : Mono i := mono_of_mono_fac hr
  let S := ShortComplex.cokernelSequence i
  have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact i
  let split := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
  exact (isFiniteLocallyFree X).prop_of_retract ⟨split.s, S.g, split.s_g⟩ E.property

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
