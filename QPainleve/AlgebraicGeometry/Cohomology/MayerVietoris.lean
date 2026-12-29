/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.MayerVietoris
import Mathlib.Algebra.Category.Grp.Zero

/-! # Vanishing on a two-open cover -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}

/-- Vanishing on a union and on the intersection implies vanishing on
each member of a two-open cover in the same degree. -/
theorem subsingleton_cohomologyOn_of_sup_of_inf (q : ℕ)
    (h : Subsingleton (cohomologyOn M q (U ⊔ V)))
    (hi : Subsingleton (cohomologyOn M q (U ⊓ V))) :
    Subsingleton (cohomologyOn M q U) := by
  have h₁ := AddCommGrpCat.isZero_iff_subsingleton.mpr h
  have h₂ := AddCommGrpCat.isZero_iff_subsingleton.mpr hi
  have hex := (mayerVietorisSequence_exact M U V q (q + 1) rfl).exact 0
  have hzero : IsZero (cohomologyOn M q U ⊞ cohomologyOn M q V) :=
    hex.isZero_X₂ (h₁.eq_of_src _ _) (h₂.eq_of_tgt _ _)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp (hzero.of_mono biprod.inl)

end AlgebraicGeometry.Scheme.Modules
