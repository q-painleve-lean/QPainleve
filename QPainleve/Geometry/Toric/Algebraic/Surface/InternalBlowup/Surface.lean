/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.InternalBlowup.Basic
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective

/-!
# Surface properties of internal blowups of complete regular fans

An ordered internal blowup tower over a complete regular rank-two toric surface over a field
remains projective, integral, and smooth of relative dimension two over the base field.
-/

public section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] [PerfectField k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N)
  (s : Fin n → Φ.Ray) (c : Fin n → kˣ)

local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "Y" => Sigma.fst model
local notation "π" => BlowupTower.toBase U
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))

include hΦ hc

/-- The structure morphism through the toric base is projective and smooth
of relative dimension two, with integral source. -/
theorem isProjectiveOver_and_isIntegral_and_smoothOfRelativeDimension_internalBlowupTower :
    let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
    (Y).IsProjectiveOver k ∧ IsIntegral Y ∧ SmoothOfRelativeDimension 2 (π ≫ fZ) := by
  have := hc.nonempty_cones
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  have : (π).IsOver (Spec (.of k)) := ⟨rfl⟩
  have := Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  have hp := (U).isProjectiveOver k
  have hi := isIntegral_internalBlowupTower k b s c hΦ
  have hs : SmoothOfRelativeDimension 2 (π ≫ fZ) := by
    rw [Φ.finiteFanScheme_over k]
    exact smoothOfRelativeDimension_internalBlowupTower k b s c hΦ
  exact ⟨hp, hi, hs⟩

/-- The internal blowup is an integral projective surface with factorial stalks.
The structure morphism is the composite through the toric base. -/
theorem isProjectiveOver_and_isIntegral_internalBlowupTower :
    let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
    (Y).IsProjectiveOver k ∧ IsIntegral Y ∧ IsNoetherian Y ∧
      (∀ x : ↥(Y), UniqueFactorizationMonoid ((Y).presheaf.stalk x)) ∧
      topologicalKrullDim ↥(Y) = 2 := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, hs⟩ :=
    isProjectiveOver_and_isIntegral_and_smoothOfRelativeDimension_internalBlowupTower k hΦ hc b s c
  exact ⟨hp, hi, isNoetherian_of_finiteType (Y ↘ Spec (.of k)),
    (π ≫ fZ).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two,
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (π ≫ fZ) (n := 2)⟩

end TauCeti.Toric.Fan
