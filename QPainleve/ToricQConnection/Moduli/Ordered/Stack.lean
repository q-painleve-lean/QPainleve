/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Ordered.Family
public import QPainleve.ToricQConnection.Moduli.Ordered.Stable
import QPainleve.ToricQConnection.Moduli.Ordered.Section
import QPainleve.CategoryTheory.Sites.Descent.CoGrothendieck.Tower

/-! # The fppf stacks of ordered and stable families

The configuration, including its torus torsor, varies with the module.
Effectivity is first applied to configurations, then to the modules on
the slice of the glued configuration.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme
open Function (FiberOrder)
open TauCeti (IsPrimitive)
open Pseudofunctor.CoGrothendieck

namespace QPainleve.ToricQConnection.configurationStack

variable (k : Type) [CommRing k] {I N : Type} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)
    (roots : Set (Fintype.linearCombination ℤ v).ker) (s : FiberOrder v) (r : I → ℕ)

local notation "J" => fppfTopology.over (Spec (CommRingCat.of k))
local notation "Ω" => configurationStack k o v d roots

/-- Ordered families satisfy fppf descent with varying configuration. -/
instance : (orderedFamily k o v d roots s r).IsStack J := by
  apply isStack_totalFamily.{1, 0, 1, 2, 1, 0} Ω (orderedOver k o v d roots s r)
  intro U x
  have := orderedOver_pullbackSection_isStack k o v d roots s r x
  exact Pseudofunctor.IsStack.of_le (GrothendieckTopology.over_mono
    (GrothendieckTopology.over_mono fppfTopology_le_fpqcTopology _) _)

/-- Stable families satisfy effective fppf descent for primitive rays.
No trivialization of the torsor or further restriction on roots is required. -/
theorem stableFamily_isStack [Fintype (Set.range v)] (hv : ∀ i, IsPrimitive (v i)) :
    (stableFamily k o v d roots s r).IsStack J := by
  apply isStack_totalFamily.{1, 0, 1, 2, 1, 0} Ω (stableOver k o v d roots s r)
  exact fun x ↦ stableOver_pullbackSection_isStack k o v d roots s r x hv

end QPainleve.ToricQConnection.configurationStack
