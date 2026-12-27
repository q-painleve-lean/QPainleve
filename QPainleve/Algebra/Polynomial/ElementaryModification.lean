/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Section
public import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.Polynomial.Projective

/-!
# Lattice modifications on the affine line

The quotient of a lattice inclusion can be supported anywhere on the
polynomial chart. A finite projective quotient over the base suffices to
preserve finite projectivity of the modified lattice. A bound by a power
of the parameter controls the support at the chosen section.
-/

public section

open scoped Polynomial

namespace Polynomial

open Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M]

/-- The parameter of a marked section is regular and the base surjects
onto its residue algebra. -/
theorem section_parameter (ξ : R) :
    IsLeftRegular (X - C ξ) ∧ Function.Surjective
      ((Ideal.Quotient.mk (Ideal.span {X - C ξ})).comp (algebraMap R R[X])) := by
  refine ⟨(monic_X_sub_C ξ).isRegular.left, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (quotientSpanXSubCAlgEquiv ξ).symm.surjective y
  exact ⟨x, (quotientSpanXSubCAlgEquiv_symm_apply ξ x).symm⟩

/-- A polynomial lattice with finite projective quotient over the base
is finite projective over the polynomial ring, independently of support. -/
theorem finite_projective_of_le {N L : Submodule R[X] M} (h : N ≤ L)
    [Module.Finite R[X] L] [Module.Projective R[X] L]
    [Module.Finite R (L ⧸ N.comap L.subtype)] [Module.Projective R (L ⧸ N.comap L.subtype)] :
    Module.Finite R[X] N ∧ Module.Projective R[X] N := by
  let W := N.comap L.subtype
  let := Module.finitePresentation_of_projective R (L ⧸ W)
  let := Module.FinitePresentation.polynomial_of_finitePresentation R (L ⧸ W)
  let := TauCeti.Polynomial.projective_of_projective_quotient W
  have hfg := Module.FinitePresentation.fg_ker W.mkQ W.mkQ_surjective
  rw [ker_mkQ] at hfg
  let := Module.Finite.iff_fg.mpr hfg
  let e := comapSubtypeEquivOfLe h
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

end Polynomial
