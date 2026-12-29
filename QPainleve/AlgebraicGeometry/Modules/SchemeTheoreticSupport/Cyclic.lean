/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SchemeTheoreticSupport.Comparison
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Annihilator
public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.GeneratorLocus

/-! # The defect of base change on scheme-theoretic supports -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U))
    (hN : ∀ V : Y.affineOpens, Module.Finite Γ(Y, V) Γ((pullback p).obj M, V))

local notation "I" => IdealSheafData.comap (annihilator M hM) p
local notation "J" => annihilator (Functor.obj (pullback p) M) hN

/-- The comparison has an ideal of exponent at most n wherever the
pullback needs at most n generators locally. -/
theorem ker_supportComparison_pow_eq_bot {n : ℕ}
    (h : ((pullback p).obj M).fittingIdeal hN n = ⊤) :
    (supportComparison p M hM hN).ker ^ n = ⊥ := by
  apply Scheme.Hom.ker_pow_eq_bot_of_ker_comp_pow_le _ (I).subschemeι
  rw [supportComparison_subschemeι, IdealSheafData.ker_subschemeι,
    IdealSheafData.ker_subschemeι]
  exact annihilator_pullback_pow_le_comap p M hM hN h

/-- A cyclic pullback suffices for exact base change. Neither the map
nor the module is required to be flat. -/
theorem annihilator_pullback_of_cyclic
    (h : ((pullback p).obj M).fittingIdeal hN 1 = ⊤) :
    (J) = (I) := by
  refine le_antisymm ?_ (comap_annihilator_le p M hM hN)
  simpa only [pow_one] using annihilator_pullback_pow_le_comap p M hM hN h

/-- Over the cyclic locus the support commutes with every base change,
including nonreduced test schemes. -/
theorem isIso_supportComparison_of_range_subset [M.IsFiniteType]
    (h : Set.range p ⊆ M.generatorLocus 1) :
    IsIso (supportComparison p M hM hN) :=
  (isIso_supportComparison_iff p M hM hN).mpr
    (annihilator_pullback_of_cyclic p M hM hN ((M.range_subset_generatorLocus_iff p 1).mp h))

end AlgebraicGeometry.Scheme.Modules
