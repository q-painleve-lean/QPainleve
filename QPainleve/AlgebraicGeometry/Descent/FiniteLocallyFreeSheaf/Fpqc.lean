/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc

/-!
# Descent of fixed rank along fpqc covering families
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {I : Type v}

/-- A quasi-coherent module is a vector bundle of rank `n` if and only if it is so on
each member of an fpqc covering family. -/
theorem isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology
    {S : I → Scheme.{u}} (p : ∀ i, S i ⟶ Y)
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y) (M : Y.Modules)
    [M.IsQuasicoherent] (n : ℕ) :
    isVectorBundleOfRank Y n M ↔
      ∀ i, isVectorBundleOfRank (S i) n ((pullback (p i)).obj M) := by
  refine ⟨fun h i ↦ isVectorBundleOfRank_pullback (p i) h,
    fun h ↦ isVectorBundleOfRank_of_mem_fpqcTopology M hp ?_⟩
  intro T f hf
  rw [← Sieve.ofArrows.fac hf]
  exact (isVectorBundleOfRank T n).prop_of_iso
    ((pullbackComp (Sieve.ofArrows.h hf) (p (Sieve.ofArrows.i hf))).app M)
    (isVectorBundleOfRank_pullback _ (h (Sieve.ofArrows.i hf)))

end AlgebraicGeometry.Scheme.Modules
