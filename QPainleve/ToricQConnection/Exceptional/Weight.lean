/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.InternalBlowup.Surface
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
import QPainleve.AlgebraicGeometry.Chow.EffectiveClass
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback
public import QPainleve.ToricQConnection.Ray.Index
import QPainleve.ToricQConnection.Ray.Marked.Degree
import QPainleve.ToricQConnection.Exceptional.ShiftedClass
public import QPainleve.ToricQConnection.Exceptional.Degree

/-! # Weighted degrees and the sign of the gluing index -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

open QPainleve.ToricQConnection QPainleve.ToricQConnection.LocalizedRay

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "d₂" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "D" ρ:arg =>
  @strictRayBoundaryClass k _ _ N V _ _ _ i Φ hc.nonempty_cones n hΦ d₂ _ U hU ρ
local notation "E" j:arg => Additive.ofMul (BlowupTower.exceptionalClass U j)
local notation "H" a:arg => Φ.rayChartDivisorToPicard k (h₀ := hc.nonempty_cones) hΦ a
local notation "π" => BlowupTower.toBase U

local notation "Y" => Sigma.fst (internalBlowupTower k b s c)
local notation "P" x:arg => Additive.ofMul (LineBundleClass.pullback π (Additive.toMul x))
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)

section

variable {K R W ι : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] [Fintype ι] (A : ι → LocalizedRay K R W)
    (ρ : ι → Φ.Ray) (σ : (Σ r, Fin (A r).length) ≃ Fin n)
    (hs : ∀ r j, s (σ ⟨r, j⟩) = ρ r)

include hc hs in
/-- Nefness bounds the shift term by the diagram weight for any shift
whose effective class satisfies the marked degree equations. -/
theorem _root_.QPainleve.ToricQConnection.LocalizedRay.mul_le_weight_of_mem_effectiveClasses
    [PerfectField k] (a : Φ.Ray → ℤ) (hH : (Additive.toMul (H a)).IsNef k fZ)
    (C δ : Additive (LineBundleClass Y)) (χ : ℤ)
    (hy : ∀ p, ⟪D p, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = -LinearMap.index ((A r).edge j)) :
    have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
    C ∈ (Y).effectiveClasses → ⟪P(H a), δ⟫ * χ ≤ ∑ r, a (ρ r) * (A r).multiplicity := by
  intro _ hC
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, _, hu, hd⟩ := isProjectiveOver_and_isIntegral_internalBlowupTower k hΦ hc b s c
  have := hc.nonempty_cones
  have : LocallyOfFiniteType fZ := by rw [Φ.finiteFanScheme_over k]; infer_instance
  rw [sum_mul_multiplicity_eq_degree_add_mul k hΦ hc b s c A ρ σ hs C δ χ hy he a,
    mul_comm χ]
  exact le_add_of_nonneg_left (intersection_nonneg_of_mem_effectiveClasses k hd (hH.pullback π) hC)

end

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

/-- Below the reference degree the gluing index of an effective class cannot
be positive. -/
theorem index_nonpos_of_sum_mul_multiplicity_lt
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (heff : have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
            C ∈ (Y).effectiveClasses)
    (href : 0 ≤ r₀) (hlt : (deg) < r₀) :
    χ ≤ 0 := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, _, hu, hd⟩ := isProjectiveOver_and_isIntegral_internalBlowupTower k hΦ hc b s c
  have := hc.nonempty_cones
  have : LocallyOfFiniteType fZ := by rw [Φ.finiteFanScheme_over k]; infer_instance
  refine shift_nonpos_of_dotProduct_lt_classIntersectionNumber_pullback
    k hΦ hc b s c C δ hy href
    (intersection_nonneg_of_mem_effectiveClasses k hd (hnef.pullback π) heff) ?_
  rw [mapDomain_eq_multiplicity A s σ.toEmbedding hs _ (fun i hi ↦ (hi (σ.surjective i)).elim) he]
  exact hlt

/-- The weighted degree of the reference diagram can be read off from the
reference class. Only ray sums, not the signs of individual indices, enter. -/
theorem sum_mul_multiplicity_eq_classIntersectionNumber_pullback
    (hy : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), δ⟫ = nₑ r j) :
    (deg) = r₀ := by
  have := hc.nonempty_cones
  rw [classIntersectionNumber_pullback_eq_dotProduct k hΦ hc b s c δ hy,
    mapDomain_eq_multiplicity A s σ.toEmbedding hs _ (fun i hi ↦ (hi (σ.surjective i)).elim) he]
  rfl

end TauCeti.Toric.Fan
