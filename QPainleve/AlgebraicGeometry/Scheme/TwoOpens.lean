/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Opens

/-! # Quasi-compactness and quasi-separatedness from a two-open cover -/

public section

namespace AlgebraicGeometry.Scheme

/-- Two affine opens with quasi-compact intersection covering a scheme
make it quasi-compact and quasi-separated. -/
theorem qcqs_of_two_affine_opens {X : Scheme} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hI : IsCompact ((U : Set X) ∩ V))
    (hc : U ⊔ V = ⊤) : CompactSpace X ∧ QuasiSeparatedSpace X := by
  refine ⟨?_, quasiSeparatedSpace_of_two_affine_opens hU hV hI hc⟩
  constructor
  simpa only [← TopologicalSpace.Opens.coe_sup, hc, TopologicalSpace.Opens.coe_top] using
    hU.isCompact.union hV.isCompact

end AlgebraicGeometry.Scheme
