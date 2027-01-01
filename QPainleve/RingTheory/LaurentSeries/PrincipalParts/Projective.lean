/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Basic
public import Mathlib.Algebra.Module.Projective
import QPainleve.RingTheory.Localization.Away.PrincipalParts
import TauCeti.RingTheory.PowerSeries.Ideal

/-! # Projectivity of principal parts on the punctured formal disc -/

public section

open scoped LaurentSeries PowerSeries
open Submodule Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M]
    {L : Submodule R⟦X⟧ M}

/-- The principal parts of a spanning projective lattice are projective
over the coefficients. Finite generation of the lattice is unnecessary. -/
theorem Submodule.projective_quotient_restrictScalars [Projective R⟦X⟧ L]
    (hL : span R⸨X⸩ (L : Set M) = ⊤) : Projective R (M ⧸ L.restrictScalars R) := by
  have : Projective R (R⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : R⟦X⟧)}) :=
    Projective.of_equiv (PowerSeries.quotientSpanXAlgEquiv R R).symm.toLinearEquiv
  exact projective_quotient_of_projective_of_span_eq_top (r := PowerSeries.X) hL
