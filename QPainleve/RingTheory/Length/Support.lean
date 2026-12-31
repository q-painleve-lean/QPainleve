/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.FiniteLength
import TauCeti.RingTheory.Artinian.FiniteLength

/-! # The prime support of a finite length module -/

public section

/-- A module of finite length has finite support, without any chain
condition on the coefficient ring. -/
theorem IsFiniteLength.finite_support {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : IsFiniteLength R M) : (Module.support R M).Finite := by
  let I := Module.annihilator R M
  have : IsArtinianRing (R ⧸ I) := TauCeti.isArtinianRing_quotient_annihilator h
  have hfin := Set.finite_range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hfin
  exact hfin.subset fun _ hp ↦ Module.annihilator_le_of_mem_support hp
