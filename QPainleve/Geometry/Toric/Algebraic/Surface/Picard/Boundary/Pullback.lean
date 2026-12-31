/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.StrictTransform
public import TauCeti.Order.Filter.TendstoCofinite

/-!
# Pullback degrees on ordered internal blowups

A functional vanishing on all strict boundary classes evaluates on a pulled back
toric divisor by summing its exceptional degrees over each ray. Positivity is
only required of these sums, so infinitely near centres may contribute with
opposite signs.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open Filter.TendstoCofinite

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] [PerfectField k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "Z" => (Φ.finiteFanScheme k)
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

/-- For a functional killing the strict boundary, the contribution from each
ray is its coefficient times the sum over all centres on that ray. -/
theorem apply_pullback_rayChartDivisorToPicard_eq_dotProduct [Fintype Φ.Ray]
    (ℓ : Pic Y →ₗ[ℤ] ℤ) (hℓ : ∀ ρ, ℓ (D ρ) = 0)
    (a : Φ.Ray → ℤ) :
    ℓ (P (H a)) = a ⬝ᵥ mapDomain s (fun j ↦ ℓ (E j)) := by
  rw [pullback_rayChartDivisorToPicard_internalBlowupTower]
  simp only [map_add, map_sum, map_zsmul, hℓ, mul_zero, Finset.sum_const_zero, zero_add,
    smul_eq_mul, dotProduct]
  exact sum_mul_mapDomain s a (fun j ↦ ℓ (E j))

/-- Vanishing on all pulled back classes is equivalent to vanishing of the sum
of exceptional degrees on each ray, with no sign assumption. -/
theorem forall_apply_pullback_eq_zero_iff_mapDomain_eq_zero
    (ℓ : Pic Y →ₗ[ℤ] ℤ) (hℓ : ∀ ρ, ℓ (D ρ) = 0) :
    (∀ x : Pic Z, ℓ (P x) = 0) ↔ mapDomain s (fun j ↦ ℓ (E j)) = 0 := by
  classical
  let := Fintype.ofFinite Φ.Ray
  constructor
  · intro h
    funext ρ
    have hh := h (H (Pi.single ρ 1))
    rw [apply_pullback_rayChartDivisorToPicard_eq_dotProduct k hΦ b s c ℓ hℓ,
      single_dotProduct, one_mul] at hh
    exact hh
  · intro h x
    obtain ⟨a, rfl⟩ := Φ.rayChartDivisorToPicard_surjective k hΦ x
    rw [apply_pullback_rayChartDivisorToPicard_eq_dotProduct k hΦ b s c ℓ hℓ, h,
      dotProduct_zero]

end TauCeti.Toric.Fan
