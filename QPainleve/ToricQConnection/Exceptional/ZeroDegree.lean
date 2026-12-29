/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Weight
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
public import QPainleve.ToricQConnection.Exceptional.Vanishing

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

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R] [AddCommGroup W]
  [Module K W] (A : Φ.Ray → LocalizedRay K R W)
  (σ : (Σ r, Fin (A r).length) ≃ Fin n) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)

local notation "χ" =>
  LinearMap.index (LinearMap.gluingDifference (fun r ↦ LocalizedRay.toTorus (A r)))
local notation "nₑ" r:arg j:arg => -LinearMap.index (LocalizedRay.edge (A r) j)
local notation "edge" => fun r ↦ LocalizedRay.edge (A r)
local notation "ctr" => fun j ↦ Ray.internalCenter k b (s j) (c j)
local notation "bdy" => Scheme.IdealSheafData.subschemeι (Φ.boundaryIdealSheaf k)

variable [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)))]
    (hf : ∀ r, (A r).FiniteEdges)

include hc hs hf

variable [IsAlgClosed k]

/-- When the torus module is finite-dimensional, the ray sums vanish. The entire
boundary-orthogonal class is then the marked contribution of the edge indices. -/
theorem eq_markedExceptionalContribution_of_finite [Fintype Φ.Ray] [Module.Finite K W]
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C⟫ = nₑ r j) :
    C = markedExceptionalContribution (V := fun r j ↦ ↥((A r).vertex j))
      (edge) (U) σ.toEmbedding := by
  have hz : mapDomain s (degE C) = 0 :=
    (mapDomain_eq_multiplicity A s σ hs (degE C) he).trans
      (funext ((forall_multiplicity_eq_zero_iff_finite A hf).mpr inferInstance))
  exact (eq_picardHom_of_mapDomain_eq_zero k hΦ hc b s c C hC hz).trans
    (picardHom_eq_markedExceptionalContribution (V := fun r j ↦ ↥((A r).vertex j))
      (edge) (U) σ (degE C) he)

variable {t : ∀ r, Fin (A r).length → K}
  (D₀ : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
  (hedge : ∀ r, (D₀ r).forward = (A r).edge)
  (hord : ∀ r l j, ConsecutiveCenters (t r) l j → σ ⟨r, j⟩ < σ ⟨r, l⟩)
  (hlabel : ∀ r l j, t r l = t r j → c (σ ⟨r, l⟩) = c (σ ⟨r, j⟩))

include hedge hord hlabel

/-- In degree zero a nonpositive Euler characteristic forces the torus to
vanish. The negative of the boundary-orthogonal class is then effective,
and is nonzero whenever some vertex survives. -/
theorem exceptionalDegrees_sign_of_finite [Module.Finite K W]
    (C : Pic Y) (hC : ∀ ρ, ⟪D ρ, C⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C⟫ = nₑ r j)
    (hχ : χ ≤ 0) :
    have := isIntegral_internalBlowupTower k b s c hΦ
    Subsingleton W ∧ -C ∈ (Y).effectiveClasses ∧
      (C = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j)) := by
  let := Fintype.ofFinite Φ.Ray
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have : SmoothOfRelativeDimension 2 fZ := by
    rw [Φ.finiteFanScheme_over k]
    exact (d₂) ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have hJ : ∀ j, ∃ p : (Φ.boundaryIdealSheaf k).subscheme, IsClosed ({p} : Set _) ∧
      ((ctr) j).val = ((Φ.boundaryIdealSheaf k).subscheme.fromSpecResidueField p).ker := by
    intro j
    obtain ⟨p, hp, _, hker⟩ :=
      (s j).exists_closedPoint_formallySmooth_internalCenter k b (c j)
    exact ⟨p, hp, hker⟩
  have : IsNoetherian (Φ.finiteFanScheme k) := isNoetherian_of_finiteType fZ
  have hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).edge j)) :=
    fun r j ↦ ((A r).finiteEdges_iff.mp (hf r) j).1
  have hg := exceptional_sign_of_index_nonpos A hk D₀ hedge (bdy) (ctr) σ.toEmbedding hJ hord
    (fun r l j h ↦ by simp only [Equiv.toEmbedding_apply, hs, hlabel r l j h]) fZ hχ
  rw [eq_markedExceptionalContribution_of_finite k hΦ hc b s c A σ hs hf C hC he]
  generalize isIntegral_internalBlowupTower k b s c hΦ = h
  revert h
  rw [internalBlowupTower_eq_alongBoundary]
  exact fun _ ↦ hg

variable (C δ : Additive (LineBundleClass (internalBlowupTower k b s c).1)) (a : Φ.Ray → ℤ)

local notation "r₀" => ⟪P(H a), δ⟫
local notation "deg" => ∑ ρ, a ρ * LocalizedRay.multiplicity (A ρ)

/-- A finite torus forces vanishing on the effective side. The positivity
assumption concerns only the reference degree. No positivity of the individual
weights or infinite-order condition on a twist is needed. -/
theorem eq_zero_of_finite_of_effective [Module.Finite K W]
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (heff : have := isIntegral_internalBlowupTower k b s c hΦ
            C ∈ (Y).effectiveClasses)
    (href : 0 < r₀) :
    χ = 0 ∧ C = 0 ∧ Subsingleton W ∧ ∀ r j, Subsingleton ((A r).vertex j) := by
  let := Fintype.ofFinite Φ.Ray
  have hr : (deg) = 0 := by
    simp [(forall_multiplicity_eq_zero_iff_finite A hf).mpr inferInstance]
  have hχ : χ = 0 := by
    refine le_antisymm (index_nonpos_of_sum_mul_multiplicity_lt k hΦ hc b s c A σ hs
      C δ a hy he hnef heff href.le (hr ▸ href)) ?_
    rw [LinearMap.index_of_surjective (LinearMap.surjective_gluingDifference
      (fun r ↦ (A r).toTorus) (fun r ↦ (A r).surjective_toTorus_of_finite))]
    exact Int.natCast_nonneg _
  simp only [hχ, zero_smul, add_zero] at hy he
  obtain ⟨hw, hn, hv⟩ := exceptionalDegrees_sign_of_finite k hΦ hc b s c A σ hs hf
    D₀ hedge hord hlabel C hy he hχ.le
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, _, hu, hd⟩ := internalBlowupTower_surface k hΦ hc b s c
  have hz := eq_zero_of_mem_effectiveClasses_of_neg_mem k hd heff hn
  exact ⟨hχ, hz, hw, hv.mp hz⟩

end TauCeti.Toric.Fan
