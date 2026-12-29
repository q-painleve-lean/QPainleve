/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.InternalBlowup.Surface
public import QPainleve.Geometry.Toric.Fan.Picard.Boundary.ExceptionalDegree
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective
public import QPainleve.ToricQConnection.Exceptional.Vanishing
import QPainleve.ToricQConnection.Exceptional.ShiftedClass

/-! # The exceptional contribution in degree zero -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open Filter.TendstoCofinite TauCeti.AlgebraicGeometry.Chow

open QPainleve.ToricQConnection QPainleve.ToricQConnection.LocalizedRay

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "Pic" Y:arg => Additive (LineBundleClass Y)
local notation "d₂" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "D" ρ:arg =>
  @strictRayBoundaryClass k _ _ N V _ _ _ i Φ hc.nonempty_cones n hΦ d₂ _ U hU ρ
local notation "E" j:arg => Additive.ofMul (BlowupTower.exceptionalClass U j)
local notation "π" => BlowupTower.toBase U

local notation "Y" => Sigma.fst (internalBlowupTower k b s c)
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R] [AddCommGroup W]
  [Module K W] (A : Φ.Ray → LocalizedRay K R W)
  (σ : (Σ r, Fin (A r).length) ≃ Fin n) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)

local notation "χ" =>
  LinearMap.index (LinearMap.gluingDifference (fun r ↦ LocalizedRay.toTorus (A r)))
local notation "nₑ" r:arg j:arg => -LinearMap.index (LocalizedRay.edge (A r) j)
local notation "edge" => fun r ↦ LocalizedRay.edge (A r)

variable [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)))]
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).edge j)))

include hc hs hk

variable [IsAlgClosed k]

/-- When the torus module is finite-dimensional, the ray sums vanish. The entire
boundary-orthogonal class is then the marked contribution of the edge indices. -/
theorem eq_markedExceptionalContribution_of_finite [Module.Finite K W]
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C⟫ = nₑ r j) :
    C = markedExceptionalContribution (V := fun r j ↦ ↥((A r).vertex j))
      (edge) (U) σ.toEmbedding := by
  have := hc.nonempty_cones
  exact LocalizedRay.eq_markedExceptionalContribution_of_finite
    k hΦ hc b s c A id σ hs hk C hC he

variable {t : ∀ r, Fin (A r).length → K}
  (D₀ : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
  (hedge : ∀ r, (D₀ r).forward = (A r).edge)
  (hord : ∀ r l j, ConsecutiveCenters (t r) l j → σ ⟨r, j⟩ < σ ⟨r, l⟩)
  (hlabel : ∀ r l j, t r l = t r j → c (σ ⟨r, l⟩) = c (σ ⟨r, j⟩))

include hedge hord hlabel

/-- In degree zero a nonpositive Euler characteristic forces the torus to
vanish. The negative of the boundary-orthogonal class is then effective,
and is nonzero whenever some vertex survives. -/
theorem neg_mem_effectiveClasses_of_finite_of_index_nonpos [Module.Finite K W]
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C⟫ = nₑ r j)
    (hχ : χ ≤ 0) :
    have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
    Subsingleton W ∧ -C ∈ (Y).effectiveClasses ∧
      (C = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j)) := by
  have := hc.nonempty_cones
  exact subsingleton_and_class_sign_of_finite_of_index_nonpos
    k hΦ hc b s c A id σ hs hk D₀ hedge hord hlabel C hC he hχ

variable (C δ : Additive (LineBundleClass (internalBlowupTower k b s c).1))

/-- A finite torus with nonpositive gluing index forces vanishing on
the effective side. No choice of weights is required. -/
theorem eq_zero_of_finite_of_effective [Module.Finite K W]
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (heff : have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
            C ∈ (Y).effectiveClasses)
    (hnonpos : χ ≤ 0) :
    χ = 0 ∧ C = 0 ∧ Subsingleton W ∧ ∀ r j, Subsingleton ((A r).vertex j) := by
  have hχ : χ = 0 := le_antisymm hnonpos (index_gluingDifference_nonneg_of_finite A)
  simp only [hχ, zero_smul, add_zero] at hy he
  obtain ⟨hw, hn, hv⟩ := neg_mem_effectiveClasses_of_finite_of_index_nonpos k hΦ hc b s c A σ
    hs hk D₀ hedge hord hlabel C hy he hχ.le
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, _, hu, hd⟩ := isProjectiveOver_and_isIntegral_internalBlowupTower k hΦ hc b s c
  have hz := eq_zero_of_mem_effectiveClasses_of_neg_mem k hd heff hn
  exact ⟨hχ, hz, hw, hv.mp hz⟩

end TauCeti.Toric.Fan
