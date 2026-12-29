/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.Pullback
public import QPainleve.AlgebraicGeometry.Blowup.Tower.ExceptionalDifference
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

variable (k : Type u) [Field k] [IsAlgClosed k] {N : Type u} {V : Type*}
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

include hΦ hc in
private theorem exists_intersection_linearMap (y : Pic Y) :
    ∃ ℓ : Pic Y →ₗ[ℤ] ℤ, ∀ x, ℓ x = ⟪x, y⟫ := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have : SmoothOfRelativeDimension 2 fZ := by
    rw [Φ.finiteFanScheme_over k]
    exact d₂ ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have : (Y).IsProjectiveOver k := (U).isProjectiveOver k (h := ⟨rfl⟩)
  have := isIntegral_internalBlowupTower k b s c hΦ
  have : SmoothOfRelativeDimension 2 ((Y) ↘ Spec (.of k)) :=
    (hU).smoothOfRelativeDimension fZ
  exact ⟨(intersectionBilinForm k Y).flip y, fun x ↦ intersectionBilinForm_apply k Y x y⟩

include hc

/-- For an orthogonal class, zero degree on each ray is equivalent to membership
in the span of exceptional differences, even for signed exceptional degrees. -/
theorem mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) :
    y ∈ (U).exceptionalDifferenceSpan s ↔ mapDomain s (degE y) = 0 := by
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have : SmoothOfRelativeDimension 2 fZ := by
    rw [Φ.finiteFanScheme_over k]
    exact d₂ ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  obtain ⟨ℓ, hℓ⟩ := exists_intersection_linearMap k hΦ hc b s c y
  have hd (ρ) : ℓ (D ρ) = 0 := (hℓ _).trans (hy ρ)
  have hp := forall_apply_pullback_eq_zero_iff_mapDomain_eq_zero k hΦ b s c ℓ hd
  simp only [hℓ] at hp
  rw [(hU).mem_exceptionalDifferenceSpan_iff k s y, hp]
  exact ⟨And.left, fun h ↦ ⟨h, h⟩⟩

/-- A positive boundary weight detects the exceptional difference span on
classes orthogonal to the strict boundary with nonnegative ray sums. -/
theorem pullback_intersection_eq_zero_iff_mem_exceptionalDifferenceSpan
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0)
    {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ) (hn : 0 ≤ mapDomain s (degE y)) :
    ⟪P(H a), y⟫ = 0 ↔ y ∈ (U).exceptionalDifferenceSpan s := by
  obtain ⟨ℓ, hℓ⟩ := exists_intersection_linearMap k hΦ hc b s c y
  have hd (ρ) : ℓ (D ρ) = 0 := (hℓ _).trans (hy ρ)
  rw [mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero k hΦ hc b s c y hy]
  have hpos := apply_pullback_rayChartDivisorToPicard_eq_zero_iff k hΦ b s c ℓ hd ha
  simp only [hℓ] at hpos
  exact hpos hn

/-- A class whose degrees cancel ray by ray has an explicit exceptional
expansion. In particular its coefficients are the negatives of its degrees. -/
theorem eq_picardHom_of_mapDomain_eq_zero
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) (hn : mapDomain s (degE y) = 0) :
    y = (U).picardHom (0, -(degE y)) := by
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have : SmoothOfRelativeDimension 2 fZ := by
    rw [Φ.finiteFanScheme_over k]
    exact d₂ ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  exact (hU).eq_picardHom_of_mem_exceptionalDifferenceSpan k
    ((mem_exceptionalDifferenceSpan_iff_mapDomain_eq_zero k hΦ hc b s c y hy).mpr hn)

/-- Intersection with a pulled back toric divisor is the weighted sum of
exceptional degrees grouped by ray. -/
theorem pullback_intersection_eq_dotProduct [Fintype Φ.Ray]
    (y : Pic Y) (hy : ∀ ρ, ⟪D ρ, y⟫ = 0) (a : Φ.Ray → ℤ) :
    ⟪P(H a), y⟫ = a ⬝ᵥ mapDomain s (degE y) := by
  obtain ⟨ℓ, hℓ⟩ := exists_intersection_linearMap k hΦ hc b s c y
  have hd (ρ) : ℓ (D ρ) = 0 := (hℓ _).trans (hy ρ)
  simpa only [hℓ] using
    apply_pullback_rayChartDivisorToPicard_eq_dotProduct k hΦ b s c ℓ hd a

/-- Positive exceptional degrees give a strictly positive reference degree.
No surjectivity of the labelling onto the rays is needed. -/
theorem pullback_intersection_pos [NeZero n]
    (δ : Pic Y) (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0) (hd : ∀ j, 0 < ⟪E j, δ⟫)
    {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ) :
    0 < ⟪P(H a), δ⟫ := by
  let := Fintype.ofFinite Φ.Ray
  rw [pullback_intersection_eq_dotProduct k hΦ hc b s c δ hδ, dotProduct,
    ← sum_mul_mapDomain]
  exact Finset.sum_pos (fun j _ ↦ mul_pos (ha (s j)) (hd j)) Finset.univ_nonempty

include hΦ in
private theorem pair_add_zsmul (x y z : Pic Y) (m : ℤ) :
    ⟪x, y + m • z⟫ = ⟪x, y⟫ + m * ⟪x, z⟫ := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨ℓ, hℓ⟩ := exists_intersection_linearMap k hΦ hc b s c x
  rw [classIntersectionNumber_comm, ← hℓ, map_add, map_zsmul, smul_eq_mul, hℓ, hℓ,
    classIntersectionNumber_comm (k := k) _ x.toMul,
    classIntersectionNumber_comm (k := k) _ x.toMul]

/-- The weighted sum of the exceptional degrees of the shifted class
is the degree of the first class plus the shift times the reference degree. -/
theorem dotProduct_mapDomain_exceptional_eq_add_mul [Fintype Φ.Ray]
    (C δ : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (χ : ℤ) (a : Φ.Ray → ℤ) :
    a ⬝ᵥ mapDomain s (degE(C + χ • δ)) =
      ⟪P(H a), C⟫ + χ * ⟪P(H a), δ⟫ := by
  have hy (ρ) : ⟪D ρ, C + χ • δ⟫ = 0 := by
    rw [pair_add_zsmul k hΦ hc b s c, hC, hδ, mul_zero, add_zero]
  rw [← pullback_intersection_eq_dotProduct k hΦ hc b s c _ hy,
    pair_add_zsmul k hΦ hc b s c]

/-- If the shifted exceptional degrees coincide with those of the shift
alone, the original boundary-orthogonal class vanishes. -/
theorem eq_zero_of_exceptionalDegrees_add_zsmul_eq
    (C δ : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (χ : ℤ)
    (he : ∀ j, ⟪E j, C + χ • δ⟫ = χ * ⟪E j, δ⟫) : C = 0 := by
  have hz : degE C = 0 := by
    funext j
    have h := he j
    rw [pair_add_zsmul k hΦ hc b s c, add_eq_right] at h
    exact h
  have hm : mapDomain s (degE C) = 0 := by
    rw [hz, ← lmapDomain_apply (R := ℤ), map_zero]
  rw [eq_picardHom_of_mapDomain_eq_zero k hΦ hc b s c C hC hm, hz, neg_zero]
  exact map_zero _

/-- Below the reference degree a nonnegative base contribution forces a
nonpositive integral shift. -/
theorem shift_nonpos_of_dotProduct_lt_pullback_intersection [Fintype Φ.Ray] [NeZero n]
    (C δ : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0) (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (hd : ∀ j, 0 < ⟪E j, δ⟫) {a : Φ.Ray → ℤ} (ha : ∀ ρ, 0 < a ρ)
    (hbase : 0 ≤ ⟪P(H a), C⟫) {χ : ℤ}
    (hlt : a ⬝ᵥ mapDomain s (degE(C + χ • δ)) < ⟪P(H a), δ⟫) : χ ≤ 0 := by
  have hpos := pullback_intersection_pos k hΦ hc b s c δ hδ hd ha
  rw [dotProduct_mapDomain_exceptional_eq_add_mul k hΦ hc b s c C δ hC hδ] at hlt
  by_contra! hχ
  exact hlt.not_ge ((le_mul_of_one_le_left hpos.le (show 1 ≤ χ by omega)).trans
    (le_add_of_nonneg_left hbase))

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

end TauCeti.Toric.Fan
