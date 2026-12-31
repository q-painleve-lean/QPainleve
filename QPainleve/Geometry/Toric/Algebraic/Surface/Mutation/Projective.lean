/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Morphism
public import QPainleve.Geometry.Toric.Algebraic.Surface.Mutation.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Blowup.Point.Projective
import QPainleve.AlgebraicGeometry.Blowup.Projective.Global
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Algebraic.Surface.Mutation.Blowup.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Projectivity of a toric elementary transformation

The two pivot blowups are isomorphic over the field. If the source is
projective, so is its point blowup, and contracting the reverse pivot preserves
projectivity by `Scheme.IsProjectiveOver.of_pointBlowup`.
-/

public section

open AlgebraicGeometry CategoryTheory Module PointedCone
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

variable (K : Type) [Field K] {N V : Type}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} (ρ : Φ.Ray)
  (b : Basis (Fin 2) ℤ N) (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones)

local notation "S" => Spec (CommRingCat.of K)
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "X" => (Φ.finiteFanScheme K)
local notation "X'" => Fan.finiteFanScheme K Ψ

/-- A toric elementary transformation of a projective regular toric surface
has projective target. -/
theorem Ray.isProjectiveOver_mutationFan [(Φ.finiteFanScheme K).IsProjectiveOver K]
    (hΦ : Φ.IsRegular) :
    let : Nonempty (Ψ).cones := ⟨Φ.mutationFanConeEquiv b hv hp hOpp ρ.toCone⟩
    (X').IsProjectiveOver K := by
  intro hcones
  let := hcones
  let I := ρ.mutationSourceCenterIdeal b (1 : Kˣ)
  let J := ρ.mutationTargetCenterIdeal b hOpp (1 : Kˣ)
  let a := ρ.mutationBlowupIso b hOpp (1 : Kˣ)
  let : I.blowup.Over S := ⟨I.blowupToBase ≫ (X ↘ S)⟩
  let : J.blowup.Over S := ⟨J.blowupToBase ≫ (X' ↘ S)⟩
  let : I.blowup.IsProjectiveOver K := I.isProjectiveOver_blowup_of_isNoetherianRing K
  have ha : a.hom ≫ J.blowupToBase ≫ (X' ↘ S) = I.blowupToBase ≫ (X ↘ S) :=
    by
      simpa only [Fan.finiteFanScheme_over] using
        ρ.mutationBlowupIso_hom_comp_toBase b hOpp (1 : Kˣ)
  have : a.hom.IsOver S := ⟨ha⟩
  have hJ : J.blowup.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K a.inv
  let τ := Φ.mutationFanCenterRays b (fun _ : Unit ↦ ρ) () hOpp ()
  have hdim : finrank ℤ N = 2 := (finrank_eq_card_basis b).trans (Fintype.card_fin 2)
  let p := τ.binomialCenter K hdim (b.detDualEquiv_self τ.primitiveGenerator)
    (τ.surjective_detCharacter b) (1 : Kˣ)⁻¹
  have hpClosed : IsClosed ({p (IsLocalRing.closedPoint K)} : Set X') :=
    isClosed_singleton_of_section (τ.binomialCenter_comp_structureMap K hdim
      (b.detDualEquiv_self τ.primitiveGenerator) (τ.surjective_detCharacter b) (1 : Kˣ)⁻¹)
  have hJp : J = ((X').fromSpecResidueField (p (IsLocalRing.closedPoint K))).ker :=
    (ρ.mutationTargetCenterIdeal_eq b hOpp (1 : Kˣ)).trans p.ker_eq_ker_fromSpecResidueField
  let : SmoothOfRelativeDimension 2 (X' ↘ S) := by
    rw [Fan.finiteFanScheme_over K]
    exact hdim ▸
      ((Φ.isRegular_mutationFan_iff b hv hp hOpp).mpr
        hΦ).smoothOfRelativeDimension_finiteFanSchemeToSpec K
  apply Scheme.IsProjectiveOver.of_pointBlowup _ hpClosed
  exact (congrArg (fun J : (X').IdealSheafData ↦
    let : J.blowup.Over S := ⟨J.blowupToBase ≫ (X' ↘ S)⟩
    J.blowup.IsProjectiveOver K) hJp).mp hJ

end TauCeti.Toric.Fan
