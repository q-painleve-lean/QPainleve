/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.RationalShift
public import QPainleve.Algebra.QuantumTorus.Projection.Laurent
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.GenericFiber
public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.AlgebraicGeometry.DifferenceConnection.GenericShift

/-!
# Rational shift of a transverse bundle over a domain

The complementary monomial on Laurent sections determines a semilinear
shift on the generic fiber at any cut. Projectivity of the reference
intersection and the initial grades suffices to form the bundle.
-/

public noncomputable section

open scoped nonZeroDivisors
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
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
local notation "F" => Scheme.functionField (projectiveLine R)
local notation "V" => ModuleCat.carrier (ObjectProperty.FullSubcategory.obj
  (Functor.obj (FiniteLocallyFreeSheaf.genericFiber (projectiveLine R)) E(c)))

open scoped TorusAtZero

variable {w : N} (hw : x w = 1)

local notation "p" => rayOperatorEquiv o h q hw a
local notation "ρ" => CommRingCat.Hom.hom (Scheme.Hom.functionFieldMap (Iso.hom (qShift R q)))
local notation "ht" => TorusAtZero.qShift_functionFieldMap_algebraMap R q

local notation "hT" => lsmul_T_one_eq_rayOperatorEquiv_X hw a

/-- Extend the complementary monomial to the generic fiber of the bundle
at an arbitrary cut. The scalar map is the extension of `T ↦ qT`. -/
def transverseRationalShift : V →ₛₗ[ρ] V :=
  letI := act
  haveI := tower
  (p).rationalShift hT F (L).toGenericFiber ht

local notation "G" => transverseRationalShift ha hex hD hq he hu hf hx hb c hw

theorem bijective_transverseRationalShift : Function.Bijective G := by
  let := act
  have := tower
  exact (p).bijective_rationalShift hT F (L).toGenericFiber ht

@[simp] theorem transverseRationalShift_toGenericFiber (m : M) :
    letI := act
    G ((L).toGenericFiber m) =
      (L).toGenericFiber (a (of (ofAdd (o.intersectionForm w))) m) := by
  let := act
  have := tower
  rw [transverseRationalShift, Operators.rationalShift_apply, rayOperatorEquiv_F]

/-- A semilinear shift is determined by the complementary monomial on Laurent sections. -/
theorem eq_transverseRationalShift_iff (B : V →ₛₗ[ρ] V) :
    letI := act
    B = G ↔ ∀ m, B ((L).toGenericFiber m) =
      (L).toGenericFiber (a (of (ofAdd (o.intersectionForm w))) m) := by
  let := act
  have := tower
  rw [transverseRationalShift, Operators.eq_rationalShift_iff, rayOperatorEquiv_F]
  exact forall_congr' fun _ ↦ eq_comm

local notation "σ" => qShift R q

/-- The rational connection at a cut, before the twist at infinity.
It has the prescribed shift on the actual generic fiber of the glued bundle. -/
@[expose] def transverseRationalConnection : RationalDifferenceConnection σ :=
  RationalDifferenceConnection.ofGenericShift σ E(c) G
    (bijective_transverseRationalShift ha hex hD hq he hu hf hx hb c hw)

local notation "C" => transverseRationalConnection ha hex hD hq he hu hf hx hb c hw

@[simp] theorem transverseRationalConnection_bundle : (C).bundle = E(c) := by rfl

@[simp↓] theorem transverseRationalConnection_frobenius :
    (C).toFrobeniusModule.obj.frobenius = G :=
  RationalDifferenceConnection.ofGenericShift_frobenius _ _ _ _

end QPainleve.IntegralTorus
