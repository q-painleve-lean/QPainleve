/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Shift
import TauCeti.Logic.Equiv.Basic

/-!
# Recovering the Laurent shift from a connection

The connection is an isomorphism on the torus into the pullback.
Inverting it and composing with the canonical shift of sections gives
a bijective semilinear map. We allow distinct source and target sheaves
and compare squares before imposing any conditions at the two ends.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σ" => Iso.hom (qShift R q)
local notation "S(" X ")" => Functor.obj (pullback σ) X
local notation "τ" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "s(" X ")" => qShiftTorusSections R q X

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable {M N : (projectiveLine R).Modules}

/-- Linearization preserves and reflects bijectivity. -/
@[simp] theorem bijective_qShiftTorusLinearization_iff (f : Γ(M, U) →ₛₗ[τ] Γ(N, U)) :
    Function.Bijective (qShiftTorusLinearization R q f) ↔ Function.Bijective f := by
  rw [← (bijective_qShiftTorusSections R q M).of_comp_iff]
  simp only [Function.comp_def, qShiftTorusLinearization_apply]

local notation "Conn(" M "," N ")" => Γ(N, U) ≃ₗ[Γ(P, U)] Γ(S(M), U)
local notation "Op(" M "," N ")" =>
  {f : Γ(M, U) →ₛₗ[τ] Γ(N, U) // Function.Bijective f}

/-- A connection from `N` into the shift of `M` corresponds to a bijective
semilinear map from Laurent sections of `M` to those of `N`. -/
def qShiftTorusConnectionEquiv (M N : (projectiveLine R).Modules) :
    Conn(M,N) ≃ Op(M,N) where
  toFun A := ⟨(qShiftTorusLinearization R q).symm A.symm.toLinearMap, by
    rw [← bijective_qShiftTorusLinearization_iff R q, AddEquiv.apply_symm_apply]
    exact A.symm.bijective⟩
  invFun f := (LinearEquiv.ofBijective (qShiftTorusLinearization R q f.val)
    ((bijective_qShiftTorusLinearization_iff R q _).mpr f.property)).symm
  left_inv A := by
    ext x
    dsimp only
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, AddEquiv.apply_symm_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    exact (qShiftTorusLinearization R q).symm_apply_apply f.val

local notation "C(" M "," N ")" => qShiftTorusConnectionEquiv R q M N

@[simp] theorem qShiftTorusConnectionEquiv_apply (A : Conn(M,N)) (x : Γ(M, U)) :
    (C(M,N) A).val x = A.symm (s(M) x) := by
  simp [qShiftTorusConnectionEquiv]

@[simp] theorem qShiftTorusConnectionEquiv_symm_symm_apply (f : Op(M,N)) (x : Γ(S(M), U)) :
    ((C(M,N)).symm f).symm x = qShiftTorusLinearization R q f.val x := by rfl

@[simp] theorem qShiftTorusConnectionEquiv_symm_apply (f : Op(M,N)) (x : Γ(M, U)) :
    (C(M,N)).symm f (f.val x) = s(M) x := by
  rw [← LinearEquiv.eq_symm_apply, qShiftTorusConnectionEquiv_symm_symm_apply,
    qShiftTorusLinearization_apply]

@[simp] theorem qShiftTorusLinearization_qShiftTorusConnectionEquiv (A : Conn(M,N)) :
    qShiftTorusLinearization R q (C(M,N) A).val = A.symm.toLinearMap :=
  (qShiftTorusLinearization R q).apply_symm_apply A.symm.toLinearMap

/-- The horizontal square is equivalent to commutation with the two
recovered operators. The comparison on unshifted targets only needs
to be defined over the torus. -/
theorem comp_qShiftTorusConnection_eq_iff {M' N' : (projectiveLine R).Modules}
    (A : Conn(M,N)) (B : Conn(M',N')) (φ : M ⟶ M')
    (v : Γ(N, U) →ₗ[Γ(P, U)] Γ(N', U)) :
    (((pullback σ).map φ).appₗ U).comp A.toLinearMap = B.toLinearMap.comp v ↔
      ∀ x, v ((C(M,N) A).val x) = (C(M',N') B).val (φ.appₗ U x) := by
  rw [← comp_qShiftTorusLinearization_eq_iff, qShiftTorusLinearization_qShiftTorusConnectionEquiv,
    qShiftTorusLinearization_qShiftTorusConnectionEquiv, ← LinearMap.coe_injective.eq_iff,
    ← LinearMap.coe_injective.eq_iff]
  exact eq_comm.trans ((Equiv.comp_eq_comp_iff_symm_comp_eq_comp_symm
    A.toEquiv B.toEquiv v (((pullback σ).map φ).appₗ U)).trans eq_comm)

end TauCeti.AlgebraicGeometry.projectiveLine
