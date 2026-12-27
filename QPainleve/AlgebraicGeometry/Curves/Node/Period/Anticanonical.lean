/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Notation
public import QPainleve.AlgebraicGeometry.Curves.Node.Period.CycleAction
public import QPainleve.AlgebraicGeometry.Curves.Node.Period.Restriction
public import QPainleve.AlgebraicGeometry.Curves.Node.Reindex
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Fan.Presentation.Genus

import QPainleve.Geometry.Toric.Fan.Presentation.Induction

/-!
# Period of a numbered anticanonical cycle

On a smooth projective rational surface a toric presentation supplies genus zero
for every normalized component. Only the numbering enters the resulting character.
Reversing the numbering inverts it.
-/

public section

open AlgebraicGeometry CategoryTheory QPainleve
open TauCeti.AlgebraicGeometry TauCeti.Toric LineBundleClass

open scoped QPainleve.RationalSurface

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [NeZero (2 : k₀)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "g(" X ")" => (X ↘ S)
local notation "K(" X ")" => LineBundleClass.mk (Scheme.canonicalBundle k₀ X 2)

variable {X : Scheme} [X.Over (Spec (.of k₀))] [X.IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k₀))]
  [Scheme.IsRationalOver (X ↘ Spec (.of k₀))]
  {D : X.IdealSheafData} [PrestableFamily (D.subscheme ↘ Spec (.of k₀))]
  {n : ℕ} [NeZero n] {ι : Type} {p : ι → (D.subscheme ↘ Spec (.of k₀)).smoothLocus}
  (hD : D.IsEffectiveCartier) (A : Scheme.NodalCycleNumbering p n)

include A in
/-- Every normalized component of a numbered anticanonical cycle on a smooth
projective rational surface has genus zero. -/
theorem IsEffectiveCartier.genus_blowupComponent_eq_zero_of_anticanonical
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (v : irreducibleComponents (D.subscheme.singularLocus k₀).blowup) :
    (D.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0 := by
  let : Smooth g(X) := SmoothOfRelativeDimension.smooth 2 _
  let : IsIntegral X := (inferInstance : Scheme.IsRationalOver g(X)).isIntegral_of_smooth
  have hpres := D.hasToricPresentation_of_anticanonical_cycle k₀ (Pi.basisFun ℤ (Fin 2))
    (isIntegralLattice_intCast 2) A hD hK
  exact hpres.genus_blowupComponent_eq_zero hD v

/-- The oriented period of a numbered anticanonical cycle on a smooth projective
rational surface. The numbering fixes the order of the branches. -/
noncomputable def IsEffectiveCartier.anticanonicalBoundaryPeriod
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) :
    withRationalSurface[k₀,X,Multiplicative (D.boundaryOrthogonal k₀) →* k₀ˣ] :=
  withRationalSurface[k₀,X,hD.boundaryPeriod
    (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A.endpoint_eq]

/-- The anticanonical character agrees with the general boundary period for any
proof of genus zero of the normalized components. -/
theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_eq_boundaryPeriod
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X))
    (gD : ∀ v : irreducibleComponents (D.subscheme.singularLocus k₀).blowup,
      (D.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0) :
    withRationalSurface[k₀,X,
      hD.anticanonicalBoundaryPeriod A hK = hD.boundaryPeriod gD A.endpoint_eq] :=
  (rfl)

/-- Changing the initial component of a numbered boundary preserves the period. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_rotate
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) (a : ZMod n) :
    withRationalSurface[k₀,X,∀ x : Multiplicative (D.boundaryOrthogonal k₀),
      hD.anticanonicalBoundaryPeriod (A.rotate a) hK x = hD.anticanonicalBoundaryPeriod A hK x] :=
  withRationalSurface[k₀,X,fun x ↦ by
    have g := hD.genus_blowupComponent_eq_zero_of_anticanonical A hK
    rw [hD.anticanonicalBoundaryPeriod_eq_boundaryPeriod (A.rotate a) hK g,
      hD.anticanonicalBoundaryPeriod_eq_boundaryPeriod A hK g,
      IsEffectiveCartier.boundaryPeriod_apply, IsEffectiveCartier.boundaryPeriod_apply]
    let : (Iso.refl D.subscheme).hom.IsOver S := by rw [Iso.refl_hom]; infer_instance
    have h := (Iso.refl D.subscheme).nodalPicardCycleMulEquiv_pullback_boundaryCycleAction
      (A.reindex (.r a)) A (hD.restrictBoundaryOrthogonal g x)
    rw [A.boundaryCycleAction_refl_reindex, DihedralGroup.cycleOrientationSign_r,
      Units.val_one, zpow_one, A.reindex_r] at h
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) h
    simp]

/-- Reversing the branch order inverts the period. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_reverse
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) :
    withRationalSurface[k₀,X,∀ x : Multiplicative (D.boundaryOrthogonal k₀),
      hD.anticanonicalBoundaryPeriod A.reverse hK x = (hD.anticanonicalBoundaryPeriod A hK x)⁻¹] :=
  withRationalSurface[k₀,X,fun x ↦ by
    have g := hD.genus_blowupComponent_eq_zero_of_anticanonical A hK
    rw [hD.anticanonicalBoundaryPeriod_eq_boundaryPeriod A.reverse hK g,
      hD.anticanonicalBoundaryPeriod_eq_boundaryPeriod A hK g,
      IsEffectiveCartier.boundaryPeriod_apply, IsEffectiveCartier.boundaryPeriod_apply]
    exact A.nodalPicardCycleMulEquiv_reverse _]

/-- The period is trivial precisely for classes restricting trivially to the boundary. -/
@[simp] theorem IsEffectiveCartier.anticanonicalBoundaryPeriod_eq_one_iff
    (hK : LineBundleClass.mk hD.toInvertibleSheaf = K(X)) :
    withRationalSurface[k₀,X,∀ x : Multiplicative (D.boundaryOrthogonal k₀),
      hD.anticanonicalBoundaryPeriod A hK x = 1 ↔ pullback D.subschemeι x.toAdd.val.toMul = 1] :=
  withRationalSurface[k₀,X,hD.boundaryPeriod_eq_one_iff
    (hD.genus_blowupComponent_eq_zero_of_anticanonical A hK) A.endpoint_eq]

end AlgebraicGeometry.Scheme.IdealSheafData
