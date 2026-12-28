/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.OperatorAction
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.RingTheory.Flat.Polynomial.Twisted.Quotient

/-! # Relative Laurent bundles from integral torus operators -/

public section

open scoped LaurentPolynomial
open Module Polynomial LaurentPolynomial

namespace QPainleve.IntegralTorus.Operators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {q : Rˣ}
    (p : Operators q (Module.End R M))
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = p.X.val)
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

local notation "z" => (algebraMap R[X] R[T;T⁻¹] Polynomial.X)

local instance laurentTower : IsScalarTower R R[X] R[T;T⁻¹] :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [Polynomial.algebraMap_eq, algebraMap_eq_toLaurent, toLaurent_C]
    rfl

include hx in
private theorem shift_algebraMap (x : M) : p.F.val (z • x) = (q : R) • z • p.F.val x := by
  have he (y : M) : z • y = p.X.val y := by
    rw [algebraMap_eq_toLaurent, toLaurent_X]
    exact DFunLike.congr_fun hx y
  rw [he, he]
  exact DFunLike.congr_fun (congrArg Units.val p.relation) x

include hx hq

/-- A torus representation finitely presented in the Laurent coordinate is
a vector bundle in that coordinate if and only if it is base flat. -/
theorem projective_laurent_iff [FinitePresentation R[T;T⁻¹] M] :
    Projective R[T;T⁻¹] M ↔ Flat R M := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M p.F
  exact projective_iff_flat_of_twisted_commute hq (F := p.F.val)
    (fun K _ _ _ ↦ e.isPure.lTensor_injective K) (Submonoid.powers (Polynomial.X : R[X]))
    (IsLocalization.Away.algebraMap_isUnit _) (p.shift_algebraMap hx)

/-- A torus-invariant Laurent submodule gives a vector bundle quotient
exactly when it is finitely generated in the Laurent coordinate and pure
over the base. This does not require the base to be Noetherian. -/
theorem projective_laurent_quotient_iff [Flat R M] [FinitePresentation R[T;T⁻¹] M]
    {P : Submodule R[T;T⁻¹] M} (hp : ∀ a, Set.MapsTo (p.lift a) P P) :
    Projective R[T;T⁻¹] (M ⧸ P) ↔ P.FG ∧ (P.restrictScalars R).subtype.IsPure := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv R M p.F
  refine Submodule.projective_quotient_iff_of_twisted_commute
    (F := e) (Submonoid.powers (Polynomial.X : R[X])) hq (IsLocalization.Away.algebraMap_isUnit _)
    (p.shift_algebraMap hx) ?_
  have hi := ((p.mapsTo_lift_iff (P.restrictScalars R)).mp hp).2
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr (fun x hx' ↦ by simpa using! hi 1 hx')
  · intro x hx'
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simpa using! hi (-1) hx'

end QPainleve.IntegralTorus.Operators
