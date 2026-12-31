/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.VectorBundle.FreeLocus

/-! # Subsheaves of bundles on a normal curve -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E F : X.Modules}

include hX in
/-- On a normal curve every quasi-coherent subsheaf of a bundle is
finite locally free, even when the quotient has torsion. -/
theorem isFiniteLocallyFree_of_mono_of_topologicalKrullDim_le_one [F.IsQuasicoherent]
    (hE : isFiniteLocallyFree X E) (i : F ⟶ E) [Mono i] : isFiniteLocallyFree X F := by
  have := isQuasicoherent_of_isFiniteLocallyFree E hE
  have : E.IsFinitePresentation := hE.2
  have := isQuasicoherent_cokernel i
  have : F.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation X.ringCatSheaf).prop_of_iso
      ((kernelIsKernel _).conePointUniqueUpToIso
        (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel i)))
      (isFinitePresentation_kernel (cokernel.π i))
  have := isPrincipalIdealRing_stalk_of_topologicalKrullDim_le_one hX
  exact isFiniteLocallyFree_of_mono hE i

end AlgebraicGeometry.Scheme.Modules
