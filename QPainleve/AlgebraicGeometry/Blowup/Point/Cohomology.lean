/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Cohomology

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Pullback
import QPainleve.AlgebraicGeometry.Blowup.RegularPair
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.AlgebraicGeometry.Modules.Pullback.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Structure-sheaf direct images for a point blowup

At a regular closed point of local dimension two, the blowup has trivial structure-sheaf
direct image and vanishing higher direct images. Consequently, pulling back finite locally free
sheaves, including line bundles, preserves their cohomology over the base ring.

We use Tau Ceti's flat base change for sections and cohomology to check the result at maximal
localizations of each affine open. The calculation at the center uses a regular parameter pair.
See [The Stacks Project, Tag 0AGS](https://stacks.math.columbia.edu/tag/0AGS) for the cohomology
of the blowup of a two-dimensional regular local ring.
-/

public section

open CategoryTheory Limits TopologicalSpace reesAlgebra RingTheory.Sequence
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

section Point

variable {X : Scheme.{u}} {p : X} [IsLocallyNoetherian X]

local notation "Iₚ" => vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)
local notation "π" => blowupToBase Iₚ

/-- The adjunction unit identifies a finite locally free sheaf with the direct image of its
pullback to the blowup of a regular closed point of local dimension two. -/
noncomputable def pointBlowupPushforwardPullbackIso
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (E : FiniteLocallyFreeSheaf X) :
    E.obj ≅ (pushforward π).obj ((Scheme.Modules.pullback π).obj E.obj) :=
  (π).pushforwardPullbackIsoOfIsIsoApp
    (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim) E ≪≫
      (pushforward π).mapIso (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E))

/-- Blowup at a regular closed point of local dimension two preserves cohomology of finite
locally free sheaves as modules over the base ring, in every degree. -/
noncomputable def pointBlowupCohomologyLinearEquiv
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    let : ((Iₚ).blowup).Over (Spec (.of R)) := ⟨π ≫ X ↘ Spec (.of R)⟩
    Cohomology E.obj n ≃ₗ[R] Cohomology ((Scheme.Modules.pullback π).obj E.obj) n :=
  let : ((Iₚ).blowup).Over (Spec (.of R)) := ⟨π ≫ X ↘ Spec (.of R)⟩
  have : (π).IsOver (Spec (.of R)) := ⟨rfl⟩
  ((π).cohomologyPullbackLinearEquivOfIsIsoApp R
    (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
    (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim) E n).trans
      (cohomologyBaseLinearEquivOfIso R
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) n)

end Point

variable {X : Scheme.{u}} (p : X) [IsLocallyNoetherian X]

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "π" => blowupToBase Iₚ

/-- Pulling back a line bundle along the blowup of a regular closed point of local
dimension two preserves its cohomology in every degree. -/
theorem nonempty_cohomologyLinearEquiv_pointBlowup_pullback
    (k : Type u) [Field k] [X.Over (Spec (.of k))]
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) (L : InvertibleSheaf X) (q : ℕ) :
    let : Scheme.Over (blowup Iₚ) (Spec (.of k)) := ⟨π ≫ X ↘ Spec (.of k)⟩
    Nonempty (Cohomology L.obj q ≃ₗ[k]
      Cohomology ((InvertibleSheaf.pullback π).obj L).obj q) := by
  rw [ker_fromSpecResidueField_eq_vanishingIdeal p]
  exact ⟨pointBlowupCohomologyLinearEquiv k hp hdim
    ((InvertibleSheaf.toFiniteLocallyFree X).obj L) q⟩

end AlgebraicGeometry.Scheme.IdealSheafData
