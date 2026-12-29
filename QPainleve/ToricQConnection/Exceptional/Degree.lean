/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.ExceptionalDegree
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective

/-!
# Integral shifts of exceptional degrees

For a shifted class orthogonal to the strict boundary, a weighted degree bound
controls the shift. Agreement with the shift on all exceptional degrees detects
vanishing of the original boundary-orthogonal class.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open Filter.TendstoCofinite TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "Pic" Y:arg => Additive (LineBundleClass Y)
local notation "d₂" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "D" ρ:arg => strictRayBoundaryClass k hΦ d₂ U hU ρ
local notation "E" j:arg => Additive.ofMul (BlowupTower.exceptionalClass U j)
local notation "H" a:arg => Φ.rayChartDivisorToPicard k hΦ a
local notation "π" => BlowupTower.toBase U

local notation "Y" => Sigma.fst (internalBlowupTower k b s c)
local notation "P" x:arg => Additive.ofMul (LineBundleClass.pullback π (Additive.toMul x))
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)
local notation "degE" y:arg => (fun j ↦ ⟪E j, y⟫)

local notation "projZ" => Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
local notation "smZ" =>
  cast (congrArg (fun d ↦ SmoothOfRelativeDimension d fZ) d₂)
    (Eq.mpr (congrArg (SmoothOfRelativeDimension _) (Φ.finiteFanScheme_over k))
      (hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k))
local notation "overY" => (OverClass.ofHom (π ≫ fZ))
local notation "projY" =>
  (@BlowupTower.isProjectiveOver _ _ _ k _ inferInstance inferInstance projZ U overY
    (@HomIsOver.mk _ _ _ _ π _ overY inferInstance rfl))
local notation "smY" =>
  (@IsClosedPointTower.smoothOfRelativeDimension _ _ _ _ k _ inferInstance hU fZ smZ)
local notation "intY" => isIntegral_internalBlowupTower k b s c hΦ
local notation "hQ" => (@intersectionBilinForm_apply k _ Y overY projY intY smY)

include hc

section

variable [PerfectField k]

/-- The weighted sum of the exceptional degrees of the shifted class
is the degree of the first class plus the shift times the reference degree.
Only the shifted class needs to be orthogonal to the boundary. -/
theorem dotProduct_mapDomain_exceptional_eq_add_mul [Fintype Φ.Ray]
    (C δ : Pic Y) (χ : ℤ) (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0) (a : Φ.Ray → ℤ) :
    a ⬝ᵥ mapDomain s (degE(C + χ • δ)) =
      ⟪P(H a), C⟫ + χ * ⟪P(H a), δ⟫ := by
  rw [← classIntersectionNumber_pullback_eq_dotProduct k hΦ hc b s c _ hy,
    ← hQ, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hQ, hQ]

/-- Below a nonnegative reference degree a nonnegative base contribution forces a
nonpositive integral shift. -/
theorem shift_nonpos_of_dotProduct_lt_classIntersectionNumber_pullback [Fintype Φ.Ray]
    (C δ : Pic Y) {χ : ℤ} (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    {a : Φ.Ray → ℤ} (href : 0 ≤ ⟪P(H a), δ⟫)
    (hbase : 0 ≤ ⟪P(H a), C⟫)
    (hlt : a ⬝ᵥ mapDomain s (degE(C + χ • δ)) < ⟪P(H a), δ⟫) : χ ≤ 0 := by
  rw [dotProduct_mapDomain_exceptional_eq_add_mul k hΦ hc b s c C δ χ hy] at hlt
  by_contra! hχ
  exact hlt.not_ge ((le_mul_of_one_le_left href (show 1 ≤ χ by omega)).trans
    (le_add_of_nonneg_left hbase))

end

section

variable [IsAlgClosed k]

/-- If the shifted exceptional degrees coincide with those of the shift
alone, the original boundary-orthogonal class vanishes. -/
theorem eq_zero_of_exceptionalDegrees_add_zsmul_eq
    (C δ : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (χ : ℤ)
    (he : ∀ j, ⟪E j, C + χ • δ⟫ = χ * ⟪E j, δ⟫) : C = 0 := by
  refine eq_zero_of_exceptionalDegrees_eq_zero k hΦ hc b s c C hC fun j ↦ ?_
  have h := he j
  rwa [← hQ, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hQ, hQ,
    add_eq_right] at h

end

end TauCeti.Toric.Fan
