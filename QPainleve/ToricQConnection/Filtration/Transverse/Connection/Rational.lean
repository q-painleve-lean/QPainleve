/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.RationalShift
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Functor
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Rational.AffineSections

/-! # The rationalization of the transverse connection -/

public noncomputable section

open CategoryTheory LinearMap Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open LaurentPolynomial Multiplicative TauCeti TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    [hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1))]
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  hp hx hb l
local notation "L" => transverseLattices ha hex hD hq he hu hf
  hp hx hb c
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
open scoped TorusAtZero

variable {w : N} (hw : x w = 1)

open RelativeDifferenceConnection

variable {I : (projectiveLine R).IdealSheafData} [Nonempty I.support.compl]
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

local notation "aff" => IsAffineOpen.inf
  (isAffineOpen_basicOpen_coord R 0) (isAffineOpen_basicOpen_coord R 1)
local notation "σ" => qShift R q
local notation "hy" => Eq.trans (Orientation.intersectionForm_transverse o h x w) hw
local notation "C" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy
local notation "A" => RelativeDifferenceConnection.mk E(c) (isoOnAffineComplement aff hI E(c) C)

/-- The generic shift defined by the complementary monomial is the
rationalization of the regular comparison on the torus. -/
theorem toRational_transverseConnection :
    (toRational σ I).obj A =
      transverseRationalConnection ha hex hD hq he hu hf hx hb c hw := by
  let := act
  apply RationalDifferenceConnection.eq_ofGenericShift
  apply (eq_transverseRationalShift_iff ha hex hD hq he hu hf hx hb c hw _).mpr
  intro z
  rw [PolynomialLattices.toGenericFiber_apply]
  erw [frobenius_toRational_isoOnAffineComplement σ aff hI
    (qShift_preimage_inf_basicOpen_coord R q).ge E(c) C,
    ← qShiftTorusSections_apply, ← PolynomialLattices.toGenericFiber_gluedLaurentEquiv L,
    gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections,
    LinearEquiv.apply_symm_apply]

end QPainleve.IntegralTorus

open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

namespace QPainleve.IntegralTorus.RayModule

open scoped QPainleve.IntegralTorus.RayModule

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Module.Free ℤ N] {R : Type u}
    [CommRing R] [IsDomain R] {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {q : Rˣ} {v : ι → N}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData} [Nonempty I.support.compl]
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))
    (X : RayModule.{u, u} o h q v)

local notation "hx" => o.isPrimitive_of_apply_transverse_eq_one h hy
local notation "σ" => qShift R q
local notation "D" => Functor.obj (toRational σ I) (connection hq hu hb hy c hI X)
local notation "hs" => And.left (Exists.choose_spec (exists_cut X))

/-- The generic connection of the transverse realization is obtained by
extending the complementary character operator. -/
theorem toRational_connection {w : N} (hw : x w = 1) (he : o.intersectionForm w = y) :
    D = transverseRationalConnection X.antitone X.exhaustive hs hq X.equivariant hu
      X.finite (hp := X.projective) hx hb c hw := by
  subst y
  rw [connection_def, ofAffineSections_def]
  exact toRational_transverseConnection X.antitone X.exhaustive hs hq X.equivariant hu
    X.finite (hp := X.projective) (o.isPrimitive_of_apply_transverse_eq_one h hy) hb c hw hI

end QPainleve.IntegralTorus.RayModule
