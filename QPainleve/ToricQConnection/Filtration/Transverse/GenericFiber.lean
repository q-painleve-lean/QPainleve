/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Laurent.RationalShift
public import QPainleve.Algebra.QuantumTorus.Projection.Invariant
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.GenericFiber
public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import TauCeti.Algebra.Algebra.Tower

/-!
# Rational subspaces of the transverse bundle

Work in the coordinate `X = q Zₓ` and take the complementary character
`y = det(w, -)`, where `x(w) = 1`. The shift on the actual generic fiber
is determined by its action on the Laurent sections. Its invariant subspaces
correspond to all invariant coefficient submodules by span and preimage.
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

variable {ι : Type*} [Finite ι] {R M : Type u} [Field R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb l
local notation "L" => transverseLattices ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c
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

private theorem projection_variable :
    letI := act
    haveI := tower
    Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = (p).X.val := by
  let := act
  have := tower
  rw [o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact laurentEval_T_one (R := R) X

local notation "hT" => projection_variable (a := a) hw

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

private theorem semiconj_fiber :
    letI := act
    Function.Semiconj (L).toGenericFiber (p).F.val G := by
  let := act
  intro m
  rw [rayOperatorEquiv_F, transverseRationalShift_toGenericFiber]

private theorem infinite_order {K : Type*} [Ring K] [Nontrivial K] {u : Kˣ}
    (hu : ∀ n : ℕ, 0 < n → IsUnit ((u : K) ^ n - 1)) : ¬ IsOfFinOrder u := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  exact (hu n hn).ne_zero (sub_eq_zero.mpr (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one]))

include ha hex hD hq he hu hf hx hb c in
private theorem finite_laurent :
    letI := act
    Module.Finite R[T;T⁻¹] M := by
  let := act
  have := (finite_projective_laurentModule R (E(c)).obj (E(c)).property).1
  exact Module.Finite.equiv (L).gluedLaurentEquiv

local notation "stable" => {W : Submodule F V // Set.MapsTo G W W}
local notation "hs" => semiconj_fiber ha hex hD hq he hu hf hx hb c hw
local notation "fin" => finite_laurent ha hex hD hq he hu hf hx hb c

/-- Rationalization of invariant submodules on the actual generic fiber.
No submodule has to be replaced by its saturation. -/
def transverseInvariantOrderIso : InvariantSubmodule a ≃o stable :=
  letI := act
  haveI := tower
  haveI := fin
  projectionInvariantOrderIso hw hT (infinite_order hq) hs

local notation "e" => transverseInvariantOrderIso ha hex hD hq he hu hf hx hb c hw

@[simp] theorem transverseInvariantOrderIso_apply (S : InvariantSubmodule a) :
    letI := act
    (e S).val = span F ((L).toGenericFiber '' S.val) := by
  let := act
  have := tower
  have := fin
  exact projectionInvariantOrderIso_apply hw hT (infinite_order hq) hs S

@[simp] theorem transverseInvariantOrderIso_symm_apply (W : stable) :
    letI := act
    haveI := tower
    ((e).symm W).val =
      ((W.val.restrictScalars R[T;T⁻¹]).comap (L).toGenericFiber).restrictScalars R := by
  let := act
  have := tower
  have := fin
  exact projectionInvariantOrderIso_symm_apply hw hT (infinite_order hq) hs W

@[simp↓] theorem mem_transverseInvariantOrderIso_iff (S : InvariantSubmodule a) (m : M) :
    letI := act
    (L).toGenericFiber m ∈ (e S).val ↔ m ∈ S.val := by
  let := act
  have := tower
  have := fin
  exact mem_projectionInvariantOrderIso_iff hw hT (infinite_order hq) hs S m

@[simp↓] theorem mem_transverseInvariantOrderIso_symm_iff (W : stable) (m : M) :
    letI := act
    m ∈ ((e).symm W).val ↔ (L).toGenericFiber m ∈ W.val := by
  let := act
  rw [← mem_transverseInvariantOrderIso_iff ha hex hD hq he hu hf hx hb c hw,
    OrderIso.apply_symm_apply]

@[simp↓] theorem transverseInvariantOrderIso_eq_bot_iff (S : InvariantSubmodule a) :
    (e S).val = ⊥ ↔ S.val = ⊥ := by
  let := act
  have := tower
  have := fin
  exact projectionInvariantOrderIso_eq_bot_iff hw hT (infinite_order hq) hs S

@[simp↓] theorem transverseInvariantOrderIso_eq_top_iff (S : InvariantSubmodule a) :
    (e S).val = ⊤ ↔ S.val = ⊤ := by
  let := act
  have := tower
  have := fin
  exact projectionInvariantOrderIso_eq_top_iff hw hT (infinite_order hq) hs S

end QPainleve.IntegralTorus
