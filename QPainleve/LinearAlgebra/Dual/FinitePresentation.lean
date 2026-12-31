/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Projective
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.Algebra.Module.FinitePresentation
import QPainleve.LinearAlgebra.Dual.Prod

/-! # Finiteness of the equations in a transpose -/

public section

open Module

namespace LinearMap

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]

private theorem fg_range_dualMap_of_finite [Module.Finite R M] (d : M →ₗ[R] N) :
    (range d.dualMap).FG := by
  obtain ⟨n, b, a, h⟩ := d.exists_comp_comp_eq_self_of_projective
  suffices range d.dualMap = range (b.comp d).dualMap by
    rw [this]
    exact Submodule.fg_range _
  rw [← dualMap_comp_dualMap]
  refine le_antisymm ?_ (range_comp_le_range _ _)
  have he : (d.dualMap.comp b.dualMap).comp a.dualMap = d.dualMap :=
    congrArg dualMap h
  have hi := range_comp_le_range a.dualMap (d.dualMap.comp b.dualMap)
  rwa [he] at hi

/-- A finite image in a projective target gives a finite image after
transposition. Neither the source nor the target has to be finite. -/
theorem fg_range_dualMap (d : M →ₗ[R] N) [Module.Finite R (range d)] :
    (range d.dualMap).FG := by
  have h := (fg_range_dualMap_of_finite (range d).subtype).map d.rangeRestrict.dualMap
  rw [← range_comp, dualMap_comp_dualMap] at h
  exact h

end

/-- A map from a finite projective module to any projective module
has a finitely presented dual cokernel. -/
theorem finitePresentation_coker_dualMap {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Module.Projective R M] [Module.Projective R N] (d : M →ₗ[R] N) :
    Module.FinitePresentation R (Dual R M ⧸ range d.dualMap) := by
  have := Module.finitePresentation_of_projective R (Dual R M)
  exact Module.FinitePresentation.quotient d.fg_range_dualMap

end LinearMap

namespace Submodule

open LinearMap

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B : Submodule R (Dual R M)}

/-- Every finitely generated system of forms is the dual image of
a map into a finite free module. -/
theorem FG.exists_range_dualMap_eq (h : B.FG) :
    ∃ (n : ℕ) (d : M →ₗ[R] Fin n → R), range d.dualMap = B := by
  obtain ⟨n, g, rfl⟩ := fg_iff_exists_fin_generating_family.mp h
  exact ⟨n, LinearMap.pi g, range_dualMap_pi_eq_span g⟩

end Submodule
