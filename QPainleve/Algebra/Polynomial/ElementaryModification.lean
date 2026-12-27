/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Submodule.Modification.Section
public import Mathlib.Algebra.Polynomial.Div
import TauCeti.RingTheory.Polynomial.Projective

/-!
# Lattice modifications on the affine line

The quotient of a lattice inclusion can be supported anywhere on the
polynomial chart. A finite projective quotient over the base suffices to
preserve finite projectivity of the modified lattice. A bound by a power
of the parameter controls the support at the chosen section.
-/

public section

open scoped Polynomial Pointwise

namespace Polynomial

open Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
    [IsScalarTower R R[X] M]

/-- The parameter of a marked section is regular and the base surjects
onto its residue algebra. -/
theorem section_parameter (ξ : R) :
    IsLeftRegular (X - C ξ) ∧ Function.Surjective
      ((Ideal.Quotient.mk (Ideal.span {X - C ξ})).comp (algebraMap R R[X])) := by
  refine ⟨(monic_X_sub_C ξ).isRegular.left, fun p ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  refine ⟨p.eval ξ, Eq.symm (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_))⟩
  exact X_sub_C_dvd_sub_C_eval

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

/-- Descending elementary modifications give a finite projective modification
bounded below by the indicated parameter power. -/
theorem finite_projective_of_section_flag (ξ : R) (L : ℕ → Submodule R[X] M) (d : ℕ)
    [Module.Finite R[X] (L 0)] [Module.Projective R[X] (L 0)]
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (ht : ∀ i < d, ∀ x ∈ L i, (X - C ξ) • x ∈ L (i + 1))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    Module.Finite R[X] (L d) ∧ Module.Projective R[X] (L d) ∧
      IsModificationAlong (Ideal.span {X - C ξ}) (L 0) (L d) ∧
      L d ≤ L 0 ∧ (X - C ξ) ^ d • L 0 ≤ L d :=
  Submodule.finite_projective_of_section_flag L d (section_parameter ξ).1
    (section_parameter ξ).2 hle ht hf hp

/-- Ascending elementary modifications tested on the complementary quotients
preserve finite projectivity and stay within the predicted parameter powers. -/
theorem finite_projective_of_section_enlargement_flag (ξ : R) (L : ℕ → Submodule R[X] M) (d : ℕ)
    [Module.Finite R[X] (L 0)] [Module.Projective R[X] (L 0)]
    (hle : ∀ i < d, L i ≤ L (i + 1))
    (ht : ∀ i < d, (X - C ξ) • L (i + 1) ≤ L i)
    (hreg : Set.InjOn (fun x : M ↦ (X - C ξ) • x) (L d))
    (hf : ∀ i < d, Module.Finite R (L i ⧸ ((X - C ξ) • L (i + 1)).comap (L i).subtype))
    (hp : ∀ i < d, Module.Projective R (L i ⧸ ((X - C ξ) • L (i + 1)).comap (L i).subtype)) :
    Module.Finite R[X] (L d) ∧ Module.Projective R[X] (L d) ∧
      IsModificationAlong (Ideal.span {X - C ξ}) (L 0) (L d) ∧
      L 0 ≤ L d ∧ (X - C ξ) ^ d • L d ≤ L 0 :=
  Submodule.finite_projective_of_section_enlargement_flag L d (section_parameter ξ).1
    (section_parameter ξ).2 hle ht hreg hf hp

end Polynomial
