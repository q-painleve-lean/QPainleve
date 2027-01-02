/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import QPainleve.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Exact.Basic
import TauCeti.RingTheory.LocalProperties.Fiber

/-! # Testing bijectivity on finite modules before localization -/

public section

open Submodule Module

/-- If a map carries one finite submodule onto a projective submodule
of at least the same fibre rank, the restriction is bijective. When the
ambient modules are localizations of those submodules, the given map
is itself bijective. No flatness of the source is required. -/
theorem LinearMap.bijective_of_map_eq_of_isLocalizedModule
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (S : Submonoid R) {U : Submodule R M} {V : Submodule R N}
    [IsLocalizedModule S U.subtype] [IsLocalizedModule S V.subtype]
    [Module.Finite R U] [Projective R V] {f : M →ₗ[R] N} (he : U.map f = V)
    (hr : ∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField (p.asIdeal.Fiber U) ≤
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber V)) :
    Function.Bijective f := by
  have ht := map_le_iff_le_comap.mp he.le
  let g : U →ₗ[R] V := f.restrict ht
  have hg : Function.Surjective g := (LinearMap.surjective_restrict_iff ht).mpr he
  exact IsLocalizedModule.bijective_of_comp_eq S U.subtype V.subtype (f := g) rfl
    (g.bijective_of_surjective_of_forall_finrank_residueField_le hg hr)
