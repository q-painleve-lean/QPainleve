/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Canonical.Primitive
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Minimal.Model
import QPainleve.AlgebraicGeometry.Modules.Differentials.Restriction
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Classification
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Hirzebruch

/-!
# Minimal Picard ranks and primitive canonical classes on rational surfaces

The plane and the Hirzebruch models bound the Picard rank of a minimal
rational surface. A rational surface of canonical square zero has Picard
rank ten, so its presentation over a minimal model includes a point blowup.
The coefficient one there makes the canonical class primitive. In particular
a positive integral multiple of the reduced boundary representing the
anticanonical class must have multiplicity one.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.Toric
open TauCeti.AlgebraicGeometry.BlowupTower LineBundleClass

namespace AlgebraicGeometry.Scheme

variable (k : Type) [Field k] [IsAlgClosed k]
variable (X : Scheme) [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [IsRationalOver (X ↘ Spec (.of k))]

local notation "S" => Spec (CommRingCat.of k)
local notation "ρ(" X ")" => Module.finrank ℤ (Additive (LineBundleClass X))
local notation "K(" X ")" => LineBundleClass.mk (canonicalBundle k X 2)

include k in
/-- A smooth projective minimal rational surface has Picard rank one or two.
The two cases follow from the plane and Hirzebruch models respectively. -/
theorem finrank_picard_of_minimal_rational_surface
    (hmin : ∀ E : X.IdealSheafData, ¬ E.IsExceptionalCurveOfFirstKind) :
    ρ(X) = 1 ∨ ρ(X) = 2 := by
  let b := Pi.basisFun ℤ (Fin 2)
  rcases X.exists_iso_projectivePlane_or_hirzebruch k b (isIntegralLattice_intCast 2) hmin with
    ⟨e, _⟩ | ⟨Φ, hΦ, _, n, r, e, _, hr, _⟩
  · left
    let c := (Pi.basisFun k (Fin 3)).reindex Equiv.ulift.symm
    let a := c.polynomialProjIso
    rw [← ((LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv).finrank_eq]
    rw [← ((LineBundleClass.pullbackEquiv a).toAdditive.toIntLinearEquiv).finrank_eq]
    exact LineBundleClass.finrank_projectivePlane k
  · right
    have : Nonempty Φ.cones := ⟨(r 0).toCone⟩
    rw [((LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv).finrank_eq]
    exact (Module.finrank_eq_card_basis
      (Fan.hirzebruchPicardBasis k b (n : ℤ) hΦ r hr)).trans (Fintype.card_fin 2)

/-- A smooth projective rational surface of Picard rank greater than two has
primitive canonical class. The minimal model must have been blown up at least once. -/
theorem isPrimitive_canonicalBundle_of_finrank (hr : 2 < ρ(X)) :
    TauCeti.IsPrimitive (Additive.ofMul K(X)) := by
  obtain ⟨Y, s, n, W, T, e, hY, hs, hrat, hmin, hT, he, hρ⟩ :=
    X.exists_isClosedPointTower_of_minimal_model k
  let : Y.Over S := ⟨s⟩
  have : SmoothOfRelativeDimension 2 (Y ↘ S) := hs
  have : IsRationalOver (Y ↘ S) := hrat
  have hm := Y.finrank_picard_of_minimal_rational_surface k hmin
  have hn : 0 < n := by omega
  have : Smooth (Y ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  have : IsIntegral Y := (inferInstance : IsRationalOver (Y ↘ S)).isIntegral_of_smooth
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ S)
  let : W.Over S := ⟨T.toBase ≫ s⟩
  have : SmoothOfRelativeDimension 2 (W ↘ S) := hT.smoothOfRelativeDimension s
  have : e.hom.IsOver S := ⟨he⟩
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  have : IsNoetherian W := T.isNoetherian
  let f : Additive (LineBundleClass W) ≃ₗ[ℤ] Additive (LineBundleClass X) :=
    (LineBundleClass.pullbackEquiv e).toAdditive.toIntLinearEquiv
  have hcl : f (Additive.ofMul K(W)) = Additive.ofMul K(X) := by
    simp only [f, AddEquiv.coe_toIntLinearEquiv, MulEquiv.toAdditive_apply_apply,
      toMul_ofMul, LineBundleClass.pullbackEquiv_apply, LineBundleClass.pullback_mk,
      LineBundleClass.mk_pullback_canonicalBundle]
  rw [← hcl, LinearEquiv.isPrimitive_iff]
  exact hT.isPrimitive_canonicalClass k hn

/-- A smooth projective rational surface with canonical square less than eight
has primitive canonical class. In particular this includes square zero. -/
theorem isPrimitive_canonicalBundle_of_square_lt_eight
    (h : Chow.classIntersectionNumber k X K(X) K(X) < 8) :
    TauCeti.IsPrimitive (Additive.ofMul K(X)) := by
  apply X.isPrimitive_canonicalBundle_of_finrank k
  have := Chow.finrank_picard_add_canonical_square_of_isRationalOver k X
  omega

end AlgebraicGeometry.Scheme
