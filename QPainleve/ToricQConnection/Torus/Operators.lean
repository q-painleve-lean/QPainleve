/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Connection
public import QPainleve.Algebra.QuantumTorus.Laurent.Shift
import QPainleve.Logic.Predicate

/-!
# Quantum torus actions recovered from connections

Fix the coordinate at zero. A torus connection is equivalent to an action
with this coordinate operator. The other generator is the inverse connection
applied to the pullback of a section. Restriction takes the horizontal
square exactly to the two intertwining equations.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σ" => Iso.hom (qShift R q)
local notation "S(" X ")" => Functor.obj (pullback σ) X
local notation "s(" X ")" => qShiftTorusSections R q X

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

local instance (M : (projectiveLine R).Modules) :
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := isScalarTower_laurentModule R M 0

local notation "Conn(" M ")" => Γ(M, U) ≃ₗ[Γ(P, U)] Γ(S(M), U)
local notation "C(" M ")" => qShiftTorusConnectionEquiv R q M M
local notation "Ops(" M ")" =>
  {B : Operators q (Module.End R Γ(M, U)) //
    Algebra.lsmul R R Γ(M, U) (T 1 : R[T;T⁻¹]) = B.X.val}

/-- The fixed-coordinate quantum torus action and the connection on
the open torus determine each other. -/
def torusOperatorsEquiv (M : (projectiveLine R).Modules) :
    Conn(M) ≃ Ops(M) :=
  (C(M)).trans (Operators.laurentShiftEquiv q Γ(M, U)).symm

local notation "B(" M ")" => torusOperatorsEquiv R q M

variable {M N : (projectiveLine R).Modules}

/-- The action is obtained by taking the recovered bijection as second generator. -/
theorem torusOperatorsEquiv_apply (A : Conn(M)) :
    (B(M) A).val = Operators.ofLaurentShift (C(M) A).property := by
  rw [torusOperatorsEquiv, Equiv.trans_apply, Operators.laurentShiftEquiv_symm_apply]

@[simp] theorem torusOperatorsEquiv_X (A : Conn(M)) :
    (B(M) A).val.X.val = Algebra.lsmul R R Γ(M, U) (T 1 : R[T;T⁻¹]) :=
  (B(M) A).property.symm

@[simp] theorem torusOperatorsEquiv_F_apply (A : Conn(M)) (x : Γ(M, U)) :
    (B(M) A).val.F.val x = A.symm (s(M) x) := by
  rw [torusOperatorsEquiv_apply, Operators.ofLaurentShift_F_apply, qShiftTorusConnectionEquiv_apply]

@[simp] theorem torusOperatorsEquiv_symm_apply (G : Ops(M)) (x : Γ(M, U)) :
    (B(M)).symm G (G.val.F.val x) = s(M) x := by
  obtain ⟨A, rfl⟩ := (B(M)).surjective G
  simp

@[simp] theorem torusOperatorsEquiv_symm_symm_qShiftTorusSections
    (G : Ops(M)) (x : Γ(M, U)) :
    ((B(M)).symm G).symm (s(M) x) = G.val.F.val x := by
  rw [LinearEquiv.symm_apply_eq, torusOperatorsEquiv_symm_apply]

/-- On the base module an intertwiner is precisely a Laurent-linear map
commuting with the two operators recovered from the connections. -/
theorem mem_intertwiners_torusOperatorsEquiv_iff
    (A : Conn(M)) (A' : Conn(N)) (u : Γ(M, U) →ₗ[R] Γ(N, U)) :
    u ∈ (B(M) A).val.intertwiners (B(N) A').val ↔
      (∀ a : Γ(P, U), ∀ x, u (a • x) = a • u x) ∧
        ∀ x, u (A.symm (s(M) x)) = A'.symm (s(N) (u x)) := by
  rw [torusOperatorsEquiv_apply, torusOperatorsEquiv_apply,
    Operators.mem_intertwiners_ofLaurentShift_iff]
  simp only [Function.Semiconj, qShiftTorusConnectionEquiv_apply]
  refine and_congr_left' ?_
  rw [(torusCoordinateAlgEquiv R 0).surjective.forall]
  simp only [laurentModuleAt_smul R _ 0]

attribute [local instance 50] isScalarTower_sectionsBaseModule

/-- A bundle map is horizontal exactly when its restriction intertwines
the quantum torus actions. The bundle map may have a kernel. -/
theorem comp_eq_iff_mem_intertwiners_torusOperatorsEquiv
    (A : Conn(M)) (A' : Conn(N)) (φ : M ⟶ N) :
    (((pullback σ).map φ).appₗ U).comp A.toLinearMap = A'.toLinearMap.comp (φ.appₗ U) ↔
      (φ.appₗ U).restrictScalars R ∈ (B(M) A).val.intertwiners (B(N) A').val := by
  rw [comp_qShiftTorusConnection_eq_iff, mem_intertwiners_torusOperatorsEquiv_iff]
  simp only [LinearMap.restrictScalars_apply, qShiftTorusConnectionEquiv_apply]
  exact (and_iff_right (fun a x ↦ (φ.appₗ U).map_smul a x)).symm

/-- For any family of candidate lifts with prescribed restriction, horizontality
is equivalent to intertwining the two torus actions. This reduces unique
horizontal lifting to unique lifting with the remaining conditions. -/
theorem existsUnique_horizontal_iff (α : Conn(M)) (β : Conn(N))
    {X : Type*} (f : X → (M ⟶ N)) (Q : X → Prop) (u : Γ(M, U) →ₗ[R] Γ(N, U)) :
    (∃! x, ((f x).appₗ U).restrictScalars R = u ∧
      (((pullback σ).map (f x)).appₗ U).comp α.toLinearMap =
        β.toLinearMap.comp ((f x).appₗ U) ∧ Q x) ↔
      u ∈ (B(M) α).val.intertwiners (B(N) β).val ∧
        ∃! x, ((f x).appₗ U).restrictScalars R = u ∧ Q x := by
  simp_rw [comp_eq_iff_mem_intertwiners_torusOperatorsEquiv R q]
  rw [and_comm]
  refine Iff.trans (existsUnique_congr fun x ↦ (and_congr_right fun _ ↦
    and_comm).trans and_assoc.symm) ?_
  exact existsUnique_and_iff fun x hx ↦ by rw [hx.1]

end QPainleve.ToricQConnection
