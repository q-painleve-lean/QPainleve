/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.Pullback
public import QPainleve.AlgebraicGeometry.Blowup.Tower.ExceptionalDifference
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.Geometry.Toric.Fan.Rationality
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective

/-!
# Weighted degrees on internal toric blowups

The degree against a positive toric divisor controls the sum of exceptional
degrees on each ray for classes orthogonal to the strict boundary. In degree
zero the remaining classes are precisely combinations of differences of
total exceptional divisors over common rays.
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
local notation "Q" => (@intersectionBilinForm k _ Y overY projY intY smY)
local notation "Qf" => LinearMap.BilinForm.flipHom Q
local notation "hQ" => (@intersectionBilinForm_apply k _ Y overY projY intY smY)

include hc

section

variable [PerfectField k]

/-- Intersection with a pulled back toric divisor is the weighted sum of
exceptional degrees grouped by ray. -/
theorem pullback_intersection_eq_dotProduct [Fintype Φ.Ray]
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) (a : Φ.Ray → ℤ) :
    ⟪P(H a), y⟫ = a ⬝ᵥ mapDomain s (degE y) := by
  have hd (ρ) : Qf y (D ρ) = 0 := (hQ _ _).trans (hy ρ)
  simpa only [LinearMap.BilinForm.flip_apply, hQ] using
    apply_pullback_rayChartDivisorToPicard_eq_dotProduct k hΦ b s c (Qf y) hd a

/-- Signed exceptional degrees give a positive intersection if their sums on
each ray are nonnegative and at least one ray sum is positive. -/
theorem pullback_intersection_pos_of_mapDomain
    (δ : Pic Y) (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (hn : 0 ≤ mapDomain s (degE δ)) (hp : ∃ ρ, 0 < mapDomain s (degE δ) ρ)
    {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ) :
    0 < ⟪P(H a), δ⟫ := by
  let := Fintype.ofFinite Φ.Ray
  rw [pullback_intersection_eq_dotProduct k hΦ hc b s c δ hδ]
  obtain ⟨ρ, hρ⟩ := hp
  exact TauCeti.dotProduct_pos ha hn (Function.ne_iff.mpr ⟨ρ, hρ.ne'⟩)

/-- Positive exceptional degrees give a strictly positive reference degree.
No surjectivity of the labelling onto the rays is needed. -/
theorem pullback_intersection_pos [NeZero n]
    (δ : Pic Y) (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0) (hd : ∀ j, 0 < ⟪E j, δ⟫)
    {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ) :
    0 < ⟪P(H a), δ⟫ := by
  refine pullback_intersection_pos_of_mapDomain k hΦ hc b s c δ hδ ?_ ⟨s 0, ?_⟩ ha
  · intro ρ
    rw [mapDomain_apply]
    exact Finset.sum_nonneg fun j _ ↦ (hd j).le
  · rw [mapDomain_apply]
    exact Finset.sum_pos (fun j _ ↦ hd j) ⟨0, by simp⟩

/-- The weighted sum of the exceptional degrees of the shifted class
is the degree of the first class plus the shift times the reference degree.
Only the shifted class needs to be orthogonal to the boundary. -/
theorem dotProduct_mapDomain_exceptional_eq_add_mul [Fintype Φ.Ray]
    (C δ : Pic Y) (χ : ℤ) (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0) (a : Φ.Ray → ℤ) :
    a ⬝ᵥ mapDomain s (degE(C + χ • δ)) =
      ⟪P(H a), C⟫ + χ * ⟪P(H a), δ⟫ := by
  rw [← pullback_intersection_eq_dotProduct k hΦ hc b s c _ hy,
    ← hQ, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hQ, hQ]

/-- Below a nonnegative reference degree a nonnegative base contribution forces a
nonpositive integral shift. -/
theorem shift_nonpos_of_dotProduct_lt_pullback_intersection [Fintype Φ.Ray]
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

/-- For an orthogonal class, zero degree on each ray is equivalent to membership
in the span of exceptional differences, even for signed exceptional degrees. -/
theorem mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) :
    y ∈ (U).exceptionalDifferenceSpan s ↔ mapDomain s (degE y) = 0 := by
  have := projZ
  have := smZ
  have hd (ρ) : Qf y (D ρ) = 0 := (hQ _ _).trans (hy ρ)
  have hp := forall_apply_pullback_eq_zero_iff_mapDomain_eq_zero k hΦ b s c (Qf y) hd
  simp only [LinearMap.BilinForm.flip_apply, hQ] at hp
  have hsep := (isPerfPair_intersectionBilinForm_of_isRationalOver k
    (Φ.finiteFanScheme k)).separatingRight
  rw [(hU).mem_exceptionalDifferenceSpan_iff k hsep s y, hp]
  exact ⟨And.left, fun h ↦ ⟨h, h⟩⟩

/-- A positive boundary weight detects the exceptional difference span on
classes orthogonal to the strict boundary with nonnegative ray sums. -/
theorem pullback_intersection_eq_zero_iff_mem_exceptionalDifferenceSpan
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0)
    {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ) (hn : 0 ≤ mapDomain s (degE y)) :
    ⟪P(H a), y⟫ = 0 ↔ y ∈ (U).exceptionalDifferenceSpan s := by
  have hd (ρ) : Qf y (D ρ) = 0 := (hQ _ _).trans (hy ρ)
  rw [mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero k hΦ hc b s c y hy]
  have hpos := apply_pullback_rayChartDivisorToPicard_eq_zero_iff k hΦ b s c (Qf y) hd ha
  simp only [LinearMap.BilinForm.flip_apply, hQ] at hpos
  exact hpos hn

/-- A class whose degrees cancel ray by ray has an explicit exceptional
expansion. In particular its coefficients are the negatives of its degrees. -/
theorem eq_picardHom_of_mapDomain_eq_zero
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) (hn : mapDomain s (degE y) = 0) :
    y = (U).picardHom (0, -(degE y)) := by
  have := projZ
  have := smZ
  exact (hU).eq_picardHom_of_mem_exceptionalDifferenceSpan k
    ((mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero k hΦ hc b s c y hy).mpr hn)

/-- An orthogonal class vanishes if all its exceptional degrees vanish. -/
theorem eq_zero_of_exceptionalDegrees_eq_zero
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (he : ∀ j, ⟪E j, C⟫ = 0) : C = 0 := by
  have hz : degE C = 0 := funext he
  have hm : mapDomain s (degE C) = 0 := by
    rw [hz, ← lmapDomain_apply (R := ℤ), map_zero]
  rw [eq_picardHom_of_mapDomain_eq_zero k hΦ hc b s c C hC hm, hz, neg_zero]
  exact map_zero _

/-- If the shifted exceptional degrees coincide with those of the shift
alone, the original boundary-orthogonal class vanishes. -/
theorem eq_zero_of_exceptionalDegrees_add_zsmul_eq
    (C δ : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (χ : ℤ)
    (he : ∀ j, ⟪E j, C + χ • δ⟫ = χ * ⟪E j, δ⟫) : C = 0 := by
  refine eq_zero_of_exceptionalDegrees_eq_zero k hΦ hc b s c C hC fun j ↦ ?_
  have h := he j
  rwa [← hQ, LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_right, hQ, hQ,
    add_eq_right] at h

/-- A cancelling pair of degrees on one ray contributes the difference
in the reverse order. Thus degree `1` at the earlier centre and `-1` at the
later centre give the negative of the earlier minus the later exceptional class. -/
theorem eq_exceptional_sub_of_exceptionalDegrees_eq_single_sub_single
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0)
    {l j : Fin n} (hs : s l = s j)
    (hn : degE C = Pi.single l 1 - Pi.single j 1) :
    C = E j - E l := by
  have hm : mapDomain s (degE C) = 0 := by
    rw [← lmapDomain_apply (R := ℤ), ← LinearMap.mem_ker, ker_lmapDomain_eq_span]
    exact Submodule.subset_span ⟨l, j, hs, hn⟩
  rw [eq_picardHom_of_mapDomain_eq_zero k hΦ hc b s c C hC hm, hn, neg_sub,
    ← picardHom_apply_single, ← picardHom_apply_single, ← map_sub]
  congr 1
  ext <;> simp

end

end TauCeti.Toric.Fan
