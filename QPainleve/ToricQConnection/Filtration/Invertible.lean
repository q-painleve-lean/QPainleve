/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Defs
public import TauCeti.RingTheory.PicardGroup.RankOne

/-!
# Invertibility of toric filtration windows

A bound orthogonal to the normal class has Euler characteristic one.
Its window is therefore a line over the base ring.
-/

public section

namespace QPainleve.ToricQConnection

universe w

variable {ι R M : Type*} [Fintype ι] [CommRing R] [AddCommGroup M] [Module R M]
  {d : ι → ℤ} {P : ι → ℤ → Submodule R M}

/-- Every window of Euler characteristic one is an invertible module. -/
theorem UniversalSteps.invertible_of_orthogonal
    (hp : UniversalSteps.{w} d P)
    {h : ι → ℤ} (hh : h ⬝ᵥ d = 0) :
    Module.Invertible R (↥(⨅ i, P i (h i))) := by
  -- Only the base-ring fields of the window condition are needed.
  have hw := hp.windows (PUnit.{w+1}) h
  simp only [hh, sub_zero] at hw
  have := hw.finite (by decide)
  have := hw.projective (by decide)
  exact Module.Invertible.of_rankAtStalk_eq_one (hw.rank (by decide))

end QPainleve.ToricQConnection
