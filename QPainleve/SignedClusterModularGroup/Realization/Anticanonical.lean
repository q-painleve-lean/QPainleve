/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Presentation.Basic
public import QPainleve.SignedClusterModularGroup.Realization.Presentation

import QPainleve.Geometry.Toric.Fan.Logarithmic.InternalBlowup
import QPainleve.Geometry.Toric.Fan.Presentation.Canonical
import QPainleve.SignedClusterModularGroup.Realization.Boundary
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Anticanonical marked fibers

A marked nodal fiber supplies the actual toric presentation of its boundary
ideal. In particular, each such fiber with Cartier boundary is anticanonical.
This allows the anticanonical equality to be applied at the centers selected
by a boundary period argument.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative
open Module (Basis)
open TauCeti.AlgebraicGeometry.BlowupTower QPainleve.CharacterTorus
open TauCeti.AlgebraicGeometry TauCeti.Toric TauCeti.Toric.Fan
open Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup.CompleteToricPresentation.HasNodalModel

open GeometricRealization (Point)

variable {k : Type} [Field k] [IsAlgClosed k]

local notation "S" => Spec (CommRingCat.of k)
local notation "A[" r "]" => (Fin r → ℤ)
local notation "Centers[" r "]" => Over.mk (structureMap k A[r])
local notation "XTor[" r "]" => scheme k (Fin r →₀ ℤ)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {b : Basis (Fin 2) ℤ N} {r n : ℕ} [NeZero n] {L γ : Type}
  [AddCommGroup L] {H : LinearMap.BilinForm ℤ L}
  {Q : CompleteToricPresentation k i b r L γ} {c : Point (Over.mk (structureMap k (Fin r → ℤ)))}
  {M : MarkedSurface k n H (scheme k (Fin r →₀ ℤ))}

/-- The ordered nodal model of a marked fiber gives a toric presentation
of its actual boundary ideal. -/
theorem hasToricPresentation (h : Q.HasNodalModel c M) :
    (M.boundaryIdeal).HasToricPresentation (M.surface ↘ S) b i := by
  let := Q.complete.nonempty_cones
  let := Q.prestable
  let := Q.neZero
  obtain ⟨p, Y, d, T, e, hT, hp⟩ := (Q.hasNodalModel_iff c M).mp h
  refine ToricPresentation.hasToricPresentation
    ⟨Q.fan, Q.regular, Q.complete, Q.rays, _, d, Y, T, hT, e.symm,
      ?_, ?_⟩
  · simpa only [Iso.symm_hom, Category.assoc] using
      (congrArg (· ≫ M.surface ↘ S) hp).symm.trans p.projection_over
  · rw [← radical_comap_of_isOpenImmersion, ← comap_comp, Iso.symm_hom, ← hp]
    have hR := radical_eq_comap_internalBlowupBoundary_of_support_eq k b Q.rays _
      (Iso.refl _) (by simpa only [Iso.refl_hom, comap_id] using p.support_comap)
    simpa only [Iso.refl_hom, comap_id] using hR

/-- The Cartier boundary of an ordered marked nodal fiber is anticanonical. -/
theorem canonicalClass (h : Q.HasNodalModel c M) (hD : (M.boundaryIdeal).IsEffectiveCartier) :
    LineBundleClass.mk hD.toInvertibleSheaf =
      LineBundleClass.mk (Scheme.canonicalBundle k M.surface 2) := by
  exact h.hasToricPresentation.canonicalClass hD (by
    rw [← over_eq_subschemeι_comp]
    exact PrestableFamily.atWorstNodalOfRelativeDimensionOne)

end QPainleve.SignedClusterModularGroup.CompleteToricPresentation.HasNodalModel
