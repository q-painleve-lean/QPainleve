/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.AffineSections
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Operators

/-!
# Relative q-connections on the projective line and quantum torus actions

Fix a vector bundle and an ideal with complement the open torus. Taking
sections on this open identifies connection structures with actions having
the prescribed coordinate operator. Under this identification horizontality
of a global bundle map can be tested on the two generators.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open QPainleve.IntegralTorus
open TauCeti.AlgebraicGeometry.projectiveLine

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "shiftQ" => Iso.hom (qShift R q)
local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData} (hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

local notation "J" => FiniteLocallyFreeSheaf.pullback (Scheme.Opens.ι I.support.compl)
local notation "S" => FiniteLocallyFreeSheaf.pullback shiftQ

open scoped TorusAtZero

local instance (M : (projectiveLine R).Modules) :
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := isScalarTower_laurentModule R M 0

local notation "Ops(" V ")" =>
  {B : Operators q (Module.End R Γ(V, U)) //
    Algebra.lsmul R R Γ(V, U) (T 1 : R[T;T⁻¹]) = B.X.val}

variable (V : FiniteLocallyFreeSheaf (projectiveLine R))

/-- Connection structures on the given bundle correspond to actions
with fixed first generator on its torus sections. -/
def torusActionEquiv : ((J).obj V ≅ (J).obj ((S).obj V)) ≃ Ops(V.obj) :=
  (affineSectionsEquiv (σ := shiftQ) aff hI V).trans (torusOperatorsEquiv R q V.obj)

@[simp] theorem torusActionEquiv_apply (e : (J).obj V ≅ (J).obj ((S).obj V)) :
    torusActionEquiv R q hI V e =
      torusOperatorsEquiv R q V.obj (affineSectionsEquiv (σ := shiftQ) aff hI V e) := by rfl

@[simp] theorem torusActionEquiv_symm_apply (B : Ops(V.obj)) :
    (torusActionEquiv R q hI V).symm B =
      isoOnAffineComplement aff hI V ((torusOperatorsEquiv R q V.obj).symm B) := by
  rw [torusActionEquiv, Equiv.symm_trans_apply, affineSectionsEquiv_symm_apply]

variable (E F : RelativeDifferenceConnection (qShift R q).hom I)

/-- The quantum torus action defined by the connection, with the
coordinate at zero as its first generator. -/
def torusAction : Operators q (Module.End R Γ(E.sheaf.obj, U)) :=
  (torusActionEquiv R q hI E.sheaf E.iso).val

local notation "B(" E ")" => torusAction R q hI E

theorem torusAction_eq :
    B(E) = (torusOperatorsEquiv R q E.sheaf.obj
      (affineSectionsEquiv (σ := shiftQ) aff hI E.sheaf E.iso)).val := by
  rw [torusAction, torusActionEquiv_apply]

@[simp] theorem torusAction_X :
    B(E).X.val = Algebra.lsmul R R Γ(E.sheaf.obj, U) (T 1 : R[T;T⁻¹]) :=
  (torusActionEquiv R q hI E.sheaf E.iso).property.symm

@[simp] theorem torusAction_F_apply (x : Γ(E.sheaf.obj, U)) :
    B(E).F.val x = (affineSectionsEquiv (σ := shiftQ) aff hI E.sheaf E.iso).symm
      (qShiftTorusSections R q E.sheaf.obj x) := by
  rw [torusAction_eq, torusOperatorsEquiv_F_apply]

/-- Intertwining the two operators forces linearity over all regular
functions on the torus. The remaining equation is equivariance for
the shift acting on sections. -/
theorem mem_intertwiners_torusAction_iff (u : Γ(E.sheaf.obj, U) →ₗ[R] Γ(F.sheaf.obj, U)) :
    u ∈ B(E).intertwiners B(F) ↔
      (∀ a : Γ(P, U), ∀ x, u (a • x) = a • u x) ∧
        Function.Semiconj u B(E).F.val B(F).F.val := by
  simp only [Function.Semiconj, torusAction_F_apply]
  rw [torusAction_eq, torusAction_eq, mem_intertwiners_torusOperatorsEquiv_iff]

attribute [local instance 50] isScalarTower_sectionsBaseModule

/-- A bundle map is horizontal exactly when the map on torus sections
intertwines the two quantum torus actions. -/
theorem comm_iff_mem_intertwiners_torusAction (f : E.sheaf ⟶ F.sheaf) :
    E.iso.hom ≫ (J).map ((S).map f) = (J).map f ≫ F.iso.hom ↔
      (f.hom.appₗ U).restrictScalars R ∈ B(E).intertwiners B(F) := by
  rw [comm_iff_affineSectionsEquiv aff hI, comp_eq_iff_mem_intertwiners_torusOperatorsEquiv]
  rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
