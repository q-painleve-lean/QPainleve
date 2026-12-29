/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.ShiftedClass
public import QPainleve.ToricQConnection.PointSheaf.WeightedEuler
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-! # The weight of an ordinary torsion sheaf on an internal blowup -/

public section

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

open TauCeti.Toric TauCeti.Toric.Fan

namespace QPainleve.ToricQConnection.LocalizedRay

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
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)

variable {K R W ι : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] [Fintype ι] (A : ι → LocalizedRay K R W)
    (ρ : ι → Φ.Ray) (σ : (Σ r, Fin (A r).length) ≃ Fin n)
    (hs : ∀ r j, s (σ ⟨r, j⟩) = ρ r)

local notation "wt" a:arg => (∑ r, a (ρ r) * multiplicity (A r))
local notation "degH" a:arg x:arg =>
  B (LineBundleClass.pullback π (Additive.toMul (H a))) (Additive.toMul x)
local notation "χA" => LinearMap.index (LinearMap.gluingDifference (fun r ↦ toTorus (A r)))
local notation "ind" r:arg j:arg => LinearMap.index (edge (A r) j)

variable [IsAlgClosed k]
    [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)))]
    (hf : ∀ r, (A r).FiniteEdges)
    {t : ∀ r, Fin (A r).length → K}
    (L : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
    (hedge : ∀ r, (L r).forward = (A r).edge)
    (hord : ∀ r a b, ConsecutiveCenters (t r) a b → σ ⟨r, b⟩ < σ ⟨r, a⟩)
    (hlabel : ∀ r a b, t r a = t r b → c (σ ⟨r, a⟩) = c (σ ⟨r, b⟩))

include hc hs hf hedge hord hlabel

/-- Lower bounds for the weight of an ordinary torsion sheaf. The pullback may contract curves:
the exceptional sign at zero weight rules out those curves as well. -/
theorem weight_bounds_of_torsionClass
    (a : Φ.Ray → ℤ) (ha : ∀ r, 0 < a (ρ r))
    (hH : (Additive.toMul (H a)).IsNef k fZ)
    (C δ : Pic Y) (hd : 0 < degH a δ)
    (hy : ∀ p, ⟪D p, C + χA • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χA • δ⟫ = -ind r j)
    (M : (Y).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
      let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
      let := isIntegral_internalBlowupTower k b s c hΦ
      let := isNoetherian_of_finiteType (Φ.finiteFanSchemeToSpec k)
      let := (U).isNoetherian
      let := smoothOfRelativeDimension_internalBlowupTower k b s c hΦ
      let := Scheme.Hom.uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
        (π ≫ Φ.finiteFanSchemeToSpec k)
      ∀ hM : genericPoint ↥(Y) ∉ M.stalkSupport, M.torsionClass hM = C →
        lengthEulerChar k M = χA →
        degH a δ * χA ≤ wt a ∧ (0 < wt a ↔ ¬ IsZero M) := by
  intro _ _ _ _ _ _ hM hC hχ
  let : (π).IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have := (U).isProjectiveOver k
  have hdim : topologicalKrullDim ↥(Y) = 2 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (π ≫ Φ.finiteFanSchemeToSpec k) (n := 2)
  let P := LineBundleClass.pullback π (Additive.toMul (H a))
  have hw : weightedEulerChar k P (degH a δ) M hM = wt a := by
    rw [weightedEulerChar_def, hC, hχ, mul_comm, sum_mul_multiplicity_eq_degree_add_mul
      k hΦ hc b s c A ρ σ hs C δ χA hy he a]
  rw [← hw]
  refine ⟨?_, ?_⟩
  · rw [← hχ]
    exact mul_lengthEulerChar_le_weightedEulerChar k P _ M hM hdim (hH.pullback π)
  constructor
  · intro hp hz
    exact hp.ne' (weightedEulerChar_eq_zero_of_isZero k P _ M hM hz)
  · intro hn
    apply weightedEulerChar_pos_of_nonneg k M hM hdim (hH.pullback π) hd hn
    · rw [hw]
      exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha r).le
        (multiplicity_nonneg_and_eq_zero_iff A r (hf r)).1
    · rw [hw, hχ, hC, sum_mul_multiplicity_eq_degree_add_mul k hΦ hc b s c A ρ σ hs C δ χA hy he a]
      intro hz
      have h := index_and_class_of_weight_eq_zero k hΦ hc b s c A ρ σ hs hf L hedge hord
        hlabel C δ hy he a ha hz
      exact ⟨h.1, fun hχ₀ ↦ (h.2 hχ₀).2.1⟩

end QPainleve.ToricQConnection.LocalizedRay
