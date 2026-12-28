/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-! # Geometric points belong to every fppf covering sieve -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- An fppf covering sieve contains every geometric point. In particular
there is no extension of the geometric residue field in this test, even
if the chosen generators of the sieve are not locally of finite type. -/
theorem mem_of_geometricPoint_of_mem_fppfTopology {Y : Scheme.{u}} {R : Sieve Y}
    (h : R ∈ fppfTopology Y) {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y) :
    R x := by
  have : fppfPrecoverage.{u}.HasIsos := ⟨fun f ↦ f.singleton_mem_fppfPrecoverage⟩
  rw [Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at h
  obtain ⟨Q, hQ, hle⟩ := h
  rw [fppfPrecoverage] at hQ
  obtain ⟨T, g, hg, z, hz⟩ := JointlySurjective.exists_eq Q hQ (x (IsLocalRing.closedPoint K))
  have : LocallyOfFinitePresentation g := (hQ.2 hg).2
  obtain ⟨y, rfl⟩ := (g.exists_comp_eq_iff_mem_range x).mpr ⟨z, hz⟩
  exact R.downward_closed (hle _ _ hg) y

end AlgebraicGeometry.Scheme
