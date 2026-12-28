/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import QPainleve.AlgebraicGeometry.LineBundle.Ratio
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import QPainleve.AlgebraicGeometry.LineBundle.Frame.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Nonvanishing under pullback of line bundles

An affine open framed by a section of a line bundle pulls back to an open framed by
the pulled-back section. The preservation of the frame uses
`Scheme.Hom.isBaseChange_pullbackSectionsLE` on affine opens in the inverse image.
Ratios with respect to these frames commute with pullback.
-/

public section

open CategoryTheory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Pulling back a section ratio to an open in the inverse image gives the ratio
of the two pulled-back sections on that open. -/
theorem appLE_sectionRatio
    (M : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]
    (g : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (t s : Γ(M, U)) (hs : U ≤ M.nonvanishingLocus s) :
    g.appLE U V hV (M.sectionRatio t s hs) =
      ((pullback g).obj M).sectionRatio
        (g.pullbackSectionsLE M U V hV t) (g.pullbackSectionsLE M U V hV s)
        (by
          rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
          exact le_inf le_rfl (hV.trans (g.preimage_mono hs))) := by
  symm
  apply (sectionRatio_eq_iff _ _).mpr
  rw [← map_smulₛₗ (g.pullbackSectionsLE M U V hV), sectionRatio_smul]

/-- A global section with dense nonvanishing locus pulls back to a section with
dense nonvanishing locus along a dominant morphism from a preirreducible scheme. -/
theorem dense_nonvanishingLocus_pullbackSectionsLE_top
    (M : Y.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y M]
    [PreirreducibleSpace X] [Nonempty Y] (g : X ⟶ Y) [IsDominant g]
    {s : Γ(M, ⊤)} (hs : Dense (M.nonvanishingLocus s : Set Y)) :
    Dense (((pullback g).obj M).nonvanishingLocus
      (g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) : Set X) := by
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  refine (g ⁻¹ᵁ M.nonvanishingLocus s).isOpen.dense ?_
  simpa [← Set.nonempty_preimage_iff] using
    g.denseRange.inter_open_nonempty _ (M.nonvanishingLocus s).isOpen hs.nonempty

end AlgebraicGeometry.Scheme.Modules
