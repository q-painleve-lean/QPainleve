/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Blowup.Point.Ramification
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# The Jacobian ideal of a point blowup

The ramification ideal of the blowup of a closed point of a smooth surface is the exceptional
ideal. This is the case of relative dimension two of Tau Ceti's
`ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension`.

See P. Hacking, [*583C Lecture notes*, Proposition 7.2](https://paulhacking.github.io/surfaces.pdf).
-/

open CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- On the blowup of a closed point of a smooth surface over a field, the
ramification ideal is the exceptional ideal, with the canonical structure morphism
on the blowup. -/
public theorem ramificationIdealSheaf_blowup_of_smoothSurface
    (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] (hp : IsClosed ({p} : Set X)) :
    let I := (Iₚ)
    letI : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ X ↘ Spec (.of k)⟩
    haveI : I.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
    haveI : LocallyOfFiniteType (I.blowup ↘ Spec (.of k)) := by
      have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 2 _
      have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      rw [← comp_over I.blowupToBase (Spec (.of k))]
      infer_instance
    ramificationIdealSheaf k I.blowupToBase = I.comap I.blowupToBase := by
  intro I
  let : I.blowup.Over (Spec (.of k)) := ⟨I.blowupToBase ≫ X ↘ Spec (.of k)⟩
  have : I.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact (ramificationIdealSheaf_blowupToBase_of_smoothOfRelativeDimension k (d := 2) hp).trans
    (pow_one _)

end AlgebraicGeometry.Scheme.IdealSheafData
