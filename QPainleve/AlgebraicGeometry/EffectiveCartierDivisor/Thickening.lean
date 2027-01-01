/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Power
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Sum

/-! # Uniform finite thickenings on proper relative curves -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] [RelativeDimensionLE 1 (X ↘ Spec (.of R))]
    {ι : Type*} [Finite ι] (D : ι → X.IdealSheafData)
    (hD : ∀ i, (D i).IsRelativeEffectiveCartier (X ↘ Spec (.of R)))
    (F G : ι → X.Modules) [∀ i, (F i).IsQuasicoherent] [∀ i, (G i).IsQuasicoherent]
    [∀ i, (F i).IsFiniteType] [∀ i, (G i).IsFiniteType]
    (hs : ∀ i, ((F i).annihilator (fun A ↦
      (F i).finite_sections_of_isAffineOpen _ A.property)).support ≤ (D i).support)
    (ht : ∀ i, ((G i).annihilator (fun A ↦
      (G i).finite_sections_of_isAffineOpen _ A.property)).support ≤ (D i).support)

include hD hs ht

local notation "j(" i "," m ")" => subschemeι (D i ^ m)
local notation "η(" i "," m ")" => Adjunction.unit (pullbackPushforwardAdjunction j(i,m))

/-- A common jet order works simultaneously on both sides, with the marked
relative divisors allowed to vary with the index and to meet each other. -/
theorem exists_forall_isFinite_and_isIso_unit_pow :
    ∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, ∀ i,
      IsFinite ((D i ^ m).subscheme ↘ Spec (.of R)) ∧
      IsIso ((η(i,m)).app (F i)) ∧
      IsIso ((η(i,m)).app (G i)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have hg (i : ι) := (hD i).isEffectiveCartier.fg_ideal
  obtain ⟨s, hs', h₁⟩ := exists_forall_isIso_unit_pow_of_support_le D hg F _ hs
  obtain ⟨t, -, h₂⟩ := exists_forall_isIso_unit_pow_of_support_le D hg G _ ht
  exact ⟨max s t, hs'.trans_le (le_max_left ..), fun m hm i ↦
    ⟨(TauCeti.isRelativeEffectiveCartier_pow (hD i) m).isFinite,
      h₁ m ((le_max_left ..).trans hm) i, h₂ m ((le_max_right ..).trans hm) i⟩⟩

end AlgebraicGeometry.Scheme.IdealSheafData
