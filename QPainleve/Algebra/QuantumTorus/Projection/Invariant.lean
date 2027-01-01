/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Rational
public import QPainleve.Algebra.QuantumTorus.Oriented.Invariant
public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import TauCeti.Algebra.Algebra.Tower

/-!
# Invariant submodules in oriented projection coordinates

Changing coordinates does not change the lattice of invariant submodules.
Over a field, after localization and for a parameter of infinite order,
this identifies all the submodules with the rational invariant subspaces.
-/

public noncomputable section

open scoped nonZeroDivisors
open Module LaurentPolynomial Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {x : Dual ℤ N} {w : N} (hw : x w = 1)

section

variable {R M : Type*} [CommSemiring R] {q : Rˣ} [AddCommMonoid M] [Module R M]
    (a : OrientedTorus o h q →ₐ[R] Module.End R M)

local notation "p" => rayOperatorEquiv o h q hw a

local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)

/-- In projection coordinates the Laurent variable acts by the first ray operator. -/
theorem lsmul_T_one_eq_rayOperatorEquiv_X :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    haveI := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
    Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = (p).X.val := by
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  rw [o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact laurentEval_T_one (R := R) X

/-- Invariance under the oriented torus is equivalent to stability under
the representation in any ray coordinates. -/
theorem forall_mem_invtSubmodule_iff_mapsTo_rayOperatorEquiv (S : Submodule R M) :
    (∀ l, S ∈ (a l).invtSubmodule) ↔ ∀ l, Set.MapsTo ((p).lift l) S S := by
  let e := coordinateEquiv o h q (o.rayBasis_orientation h hw)
  conv_rhs => rw [e.surjective.forall]
  simp only [e, ← rayOperatorEquiv_symm_apply, Equiv.symm_apply_apply,
    End.mem_invtSubmodule_iff_forall_mem_of_mem, Set.MapsTo]
  rfl

/-- View the same invariant submodule in ray coordinates. -/
def rayInvariantOrderIso : InvariantSubmodule a ≃o
    {S : Submodule R M // ∀ l, Set.MapsTo ((p).lift l) S S} where
  toEquiv := Equiv.subtypeEquivRight (forall_mem_invtSubmodule_iff_mapsTo_rayOperatorEquiv hw a)
  map_rel_iff' := by intros; rfl

@[simp] theorem rayInvariantOrderIso_apply (S : InvariantSubmodule a) :
    (rayInvariantOrderIso hw a S).val = S.val := by rfl

@[simp] theorem rayInvariantOrderIso_symm_apply
    (S : {S : Submodule R M // ∀ l, Set.MapsTo ((p).lift l) S S}) :
    ((rayInvariantOrderIso hw a).symm S).val = S.val := by rfl

end

variable {K M : Type*} [Field K] {q : Kˣ} [AddCommGroup M] [Module K M]
    {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M] [Module.Finite K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = (rayOperatorEquiv o h q hw a).X.val)
    (hq : ¬ IsOfFinOrder q)
    {L W : Type*} [CommRing L] [Algebra K[T;T⁻¹] L] [IsFractionRing K[T;T⁻¹] L]
    [AddCommGroup W] [Module K[T;T⁻¹] W] [Module L W] [IsScalarTower K[T;T⁻¹] L W]
    {f : M →ₗ[K[T;T⁻¹]] W} [IsLocalizedModule K[T;T⁻¹]⁰ f]
    {τ : L →+* L} {G : W →ₛₗ[τ] W} (he : Function.Semiconj f
      (rayOperatorEquiv o h q hw a).F.val G)

local notation "p" => rayOperatorEquiv o h q hw a
local notation "stable" => {V : Submodule L W // Set.MapsTo G V V}

/-- Rational span and full inverse image are mutually inverse for an
oriented torus representation finite in the chosen projection. -/
def projectionInvariantOrderIso : InvariantSubmodule a ≃o stable :=
  (rayInvariantOrderIso hw a).trans ((p).rationalOrderIso hx hq he)

local notation "e" => projectionInvariantOrderIso hw hx hq he

@[simp] theorem projectionInvariantOrderIso_apply (S : InvariantSubmodule a) :
    (e S).val = Submodule.span L (f '' S.val) := by
  rw [projectionInvariantOrderIso, OrderIso.trans_apply, Operators.rationalOrderIso_apply,
    rayInvariantOrderIso_apply]

@[simp] theorem projectionInvariantOrderIso_symm_apply (V : stable) :
    ((e).symm V).val = ((V.val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K := by
  rw [projectionInvariantOrderIso, OrderIso.symm_trans_apply, rayInvariantOrderIso_symm_apply,
    Operators.rationalOrderIso_symm_apply]

@[simp↓] theorem projectionInvariantOrderIso_eq_bot_iff (S : InvariantSubmodule a) :
    (e S).val = ⊥ ↔ S.val = ⊥ := by
  rw [projectionInvariantOrderIso, OrderIso.trans_apply, Operators.rationalOrderIso_eq_bot_iff,
    rayInvariantOrderIso_apply]

@[simp↓] theorem projectionInvariantOrderIso_eq_top_iff (S : InvariantSubmodule a) :
    (e S).val = ⊤ ↔ S.val = ⊤ := by
  rw [projectionInvariantOrderIso, OrderIso.trans_apply, Operators.rationalOrderIso_eq_top_iff,
    rayInvariantOrderIso_apply]

/-- Every invariant submodule is already saturated in the Laurent direction. -/
@[simp↓] theorem mem_projectionInvariantOrderIso_iff (S : InvariantSubmodule a) (m : M) :
    f m ∈ (e S).val ↔ m ∈ S.val := by
  change m ∈ (((e S).val.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ↔ _
  rw [← projectionInvariantOrderIso_symm_apply hw hx hq he, OrderIso.symm_apply_apply]

end QPainleve.IntegralTorus
