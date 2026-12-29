/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.Nef
public import QPainleve.ToricQConnection.Exceptional.Marking
public import QPainleve.ToricQConnection.Exceptional.Degree

/-! # The weighted degree inequality for the ordinary and shifted sides -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

open QPainleve.ToricQConnection QPainleve.ToricQConnection.LocalizedRay

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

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

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R] [AddCommGroup W]
  [Module K W] [Fintype Φ.Ray] (A : Φ.Ray → LocalizedRay K R W)
  (σ : (Σ r, Fin (A r).length) ≃ Fin n) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)

local notation "χ" =>
  LinearMap.index (LinearMap.gluingDifference (fun r ↦ LocalizedRay.toTorus (A r)))
local notation "nₑ" r:arg j:arg => -LinearMap.index (LocalizedRay.edge (A r) j)

variable [PerfectField k]

variable (C δ : Additive (LineBundleClass (internalBlowupTower k b s c).1)) (a : Φ.Ray → ℤ)

local notation "r₀" => ⟪P(H a), δ⟫
local notation "deg" => ∑ ρ, a ρ * LocalizedRay.multiplicity (A ρ)

include hc hs

/-- The weighted sum of ray multiplicities is the pullback degree plus the
reference degree times the gluing index. -/
theorem sum_mul_multiplicity_eq_add_index_mul
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j) :
    (deg) = ⟪P(H a), C⟫ + χ * r₀ := by
  rw [← dotProduct_mapDomain_exceptional_eq_add_mul k hΦ hc b s c C δ χ hy,
    mapDomain_eq_multiplicity A s σ hs _ he]
  rfl

/-- An effective class bounds the index from above, even if individual
exceptional degrees have either sign. -/
theorem index_mul_le_sum_mul_multiplicity
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (heff : have := isIntegral_internalBlowupTower k b s c hΦ
            C ∈ (Y).effectiveClasses) :
    χ * r₀ ≤ (deg) := by
  rw [sum_mul_multiplicity_eq_add_index_mul k hΦ hc b s c A σ hs C δ a hy he]
  exact le_add_of_nonneg_left
    (classIntersectionNumber_pullback_nonneg_of_isNef k hΦ hc b s c hnef heff)

/-- Below the reference degree the gluing index of an effective class cannot
be positive. -/
theorem index_nonpos_of_sum_mul_multiplicity_lt
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (heff : have := isIntegral_internalBlowupTower k b s c hΦ
            C ∈ (Y).effectiveClasses)
    (href : 0 ≤ r₀) (hlt : (deg) < r₀) :
    χ ≤ 0 := by
  refine shift_nonpos_of_dotProduct_lt_classIntersectionNumber_pullback
    k hΦ hc b s c C δ hy href
    (classIntersectionNumber_pullback_nonneg_of_isNef k hΦ hc b s c hnef heff) ?_
  rw [mapDomain_eq_multiplicity A s σ hs _ he]
  exact hlt

/-- An anti-effective class bounds the index in the opposite direction. -/
theorem sum_mul_multiplicity_le_index_mul
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (hneg : have := isIntegral_internalBlowupTower k b s c hΦ
            (-C) ∈ (Y).effectiveClasses) :
    (deg) ≤ χ * r₀ := by
  have hn := classIntersectionNumber_pullback_nonneg_of_isNef k
    hΦ hc b s c hnef (a := -C) hneg
  rw [sum_mul_multiplicity_eq_add_index_mul k hΦ hc b s c A σ hs C δ a hy he]
  apply add_le_of_nonpos_left
  change 0 ≤ ⟪P(H a), -C⟫ at hn
  rw [← internalBlowupIntersectionForm_apply k hΦ hc b s c, map_neg, neg_nonneg,
    internalBlowupIntersectionForm_apply] at hn
  exact hn

/-- The weighted degree of the reference diagram can be read off from the
reference class. Only ray sums, not the signs of individual indices, enter. -/
theorem sum_mul_multiplicity_eq_reference
    (hy : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), δ⟫ = nₑ r j) :
    (deg) = r₀ := by
  rw [classIntersectionNumber_pullback_eq_dotProduct k hΦ hc b s c δ hy,
    mapDomain_eq_multiplicity A s σ hs _ he]
  rfl

end TauCeti.Toric.Fan
