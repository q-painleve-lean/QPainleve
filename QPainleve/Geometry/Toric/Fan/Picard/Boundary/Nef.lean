/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.InternalBlowup
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
import QPainleve.AlgebraicGeometry.Chow.EffectiveClass
import QPainleve.Geometry.Toric.Fan.Subdivision.Projective
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Pullback

/-! # Nef classes on internal blowups of complete regular toric surfaces -/

public section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] [PerfectField k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
  (s : Fin n → Φ.Ray) (c : Fin n → kˣ)

local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "Y" => Sigma.fst model
local notation "π" => BlowupTower.toBase U
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))

include hΦ hc

/-- The internal blowup is an integral projective surface with factorial stalks.
The structure morphism is the composite through the toric base. -/
theorem internalBlowupTower_surface :
    let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
    (Y).IsProjectiveOver k ∧ IsIntegral Y ∧ IsNoetherian Y ∧
      (∀ x : ↥(Y), UniqueFactorizationMonoid ((Y).presheaf.stalk x)) ∧
      topologicalKrullDim ↥(Y) = 2 := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  have : (π).IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have hp := (U).isProjectiveOver k
  have hi := isIntegral_internalBlowupTower k b s c hΦ
  have hs : SmoothOfRelativeDimension 2 (π ≫ fZ) := by
    rw [Φ.finiteFanScheme_over k]
    exact smoothOfRelativeDimension_internalBlowupTower k b s c hΦ
  exact ⟨hp, hi, isNoetherian_of_finiteType (Y ↘ Spec (.of k)),
    (π ≫ fZ).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (π ≫ fZ) (n := 2)⟩

/-- A nef class on the toric base pulls back to a class meeting every effective class
on the internal blowup nonnegatively. -/
theorem classIntersectionNumber_pullback_nonneg_of_isNef
    {H : LineBundleClass (Φ.finiteFanScheme k)} (hH : LineBundleClass.IsNef k fZ H)
    {a : Additive (LineBundleClass Y)} (ha :
      have := isIntegral_internalBlowupTower k b s c hΦ
      a ∈ (Y).effectiveClasses) :
    0 ≤ @classIntersectionNumber k _ Y ⟨π ≫ fZ⟩ (LineBundleClass.pullback π H) a.toMul := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  obtain ⟨hp, hi, _, hu, hd⟩ := internalBlowupTower_surface k hΦ hc b s c
  exact intersection_nonneg_of_mem_effectiveClasses k hd (hH.pullback π) ha

end TauCeti.Toric.Fan
