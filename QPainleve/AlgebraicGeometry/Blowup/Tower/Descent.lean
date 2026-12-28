/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic

import QPainleve.AlgebraicGeometry.Blowup.Descent
import TauCeti.AlgebraicGeometry.Descent.Contraction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Descent along towers of closed point blowups

The projection from a tower of closed point blowups of a smooth surface identifies the
sections of the structure sheaf on every open with those on its inverse image. The
projection is proper and surjective. A map constant on its fibers therefore descends
uniquely, and the descent preserves the specified composite to a base scheme.

The descent uses Tau Ceti's `Scheme.Hom.existsUnique_comp_eq_of_universallyClosed`.
For its use in surface factorization, see
[Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y Z S : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

namespace IsRegularPointTower

variable [IsLocallyNoetherian X] (hT : IsRegularPointTower X T)

include hT

/-- A tower of blowups at regular closed points of local dimension two is a contraction. -/
theorem isContraction_toBase : IsContraction T.toBase where
  toIsProper := T.isProper_toBase
  isIso_app := hT.isIso_app_toBase

/-- Integrality descends from the top of a regular point tower by schematic dominance. -/
theorem isIntegral_base [IsIntegral Y] : IsIntegral X := by
  have := hT.isContraction_toBase
  exact T.toBase.isIntegral_of_isSchemeTheoreticallyDominant

end IsRegularPointTower

namespace IsClosedPointTower

open QPainleve

variable {k : Type u} [Field k]
variable (hT : IsClosedPointTower X T) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]

include hT f

private theorem isContraction_toBase : IsContraction T.toBase := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact (hT.isRegularPointTower f).isContraction_toBase

/-- A smooth surface is integral if a tower of blowups at closed points over it is integral. -/
theorem isIntegral_base [IsIntegral Y] : IsIntegral X := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact (hT.isRegularPointTower f).isIntegral_base

/-- The projection of a closed point blowup tower of a smooth surface is an epimorphism. -/
theorem epi_toBase : Epi T.toBase := by
  have := hT.isContraction_toBase f
  infer_instance

/-- A morphism constant on the fibers of a closed point blowup tower of a smooth surface
descends uniquely to the base of the tower. -/
theorem existsUnique_comp_eq_toBase (g : Y ⟶ Z) (hg : Function.FactorsThrough g T.toBase) :
    ∃! h : X ⟶ Z, T.toBase ≫ h = g := by
  have := hT.isContraction_toBase f
  exact T.toBase.existsUnique_comp_eq_of_universallyClosed
    (IsContraction.isIso_app (f := T.toBase)) g hg

/-- On an open of the base of a closed point blowup tower, a morphism that is
constant on the fibers over that open descends uniquely. -/
theorem existsUnique_comp_eq_morphismRestrict (U : X.Opens) (g : Y ⟶ Z)
    (hg : Function.FactorsThrough ((T.toBase ⁻¹ᵁ U).ι ≫ g) (T.toBase ∣_ U)) :
    ∃! a : U.toScheme ⟶ Z, (T.toBase ∣_ U) ≫ a = (T.toBase ⁻¹ᵁ U).ι ≫ g := by
  have := hT.isContraction_toBase f
  exact (T.toBase ∣_ U).existsUnique_comp_eq_of_universallyClosed
    (IsContraction.isIso_app (f := T.toBase ∣_ U)) _ hg

/-- The descent of a morphism constant on a surface blowup tower's fibers preserves its
specified composite to another scheme. -/
theorem existsUnique_comp_eq_toBase_over (g : Y ⟶ Z) (p : X ⟶ S) (q : Z ⟶ S)
    (hcomm : g ≫ q = T.toBase ≫ p) (hg : Function.FactorsThrough g T.toBase) :
    ∃! h : X ⟶ Z, T.toBase ≫ h = g ∧ h ≫ q = p := by
  obtain ⟨h, hh, huniq⟩ := hT.existsUnique_comp_eq_toBase f g hg
  have := hT.epi_toBase f
  refine ⟨h, ⟨hh, (cancel_epi T.toBase).mp ?_⟩, fun h' hh' ↦ huniq h' hh'.1⟩
  rwa [← Category.assoc, hh]

end IsClosedPointTower

end TauCeti.AlgebraicGeometry.BlowupTower
