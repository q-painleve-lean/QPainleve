/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Sections
import QPainleve.Logic.Equiv.Subtype

/-!
# Recognizing horizontal maps from the transverse construction

The input is a base-linear map from the original ray module to sections
of an arbitrary connection. Intertwining the two characters forces Laurent
linearity. The only remaining conditions are on the two simultaneous bounds.
Even the isomorphism test does not assume bijectivity on the torus.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open LaurentPolynomial Multiplicative TwistedMonoidAlgebra
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open QPainleve.AlgebraicGeometry.projectiveLine

namespace QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)

variable
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

open scoped TorusAtZero

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf E)
local notation "H(" E ")" => Γ(M(E), U)
local notation "C(" X ")" => connection hq hu hb hy c hI X
local notation "B(" E ")" => torusAction R q hI E
local notation "e(" X ")" => connectionSectionsEquiv hq hu hb hy c hI X

variable (X : RayModule.{u, u} o h q v)
    (E : RelativeDifferenceConnection (qShift R q).hom I)

/-- The two generator equations in the ray module test horizontality on
the open torus. The first operator includes the normalization by `q`. -/
theorem comp_connectionSectionsEquiv_mem_intertwiners_iff
    (u : X.carrier →ₗ[R] H(E)) :
    u.comp e(X).toLinearMap ∈ B(C(X)).intertwiners B(E) ↔
      Function.Semiconj u (X.action (o.projectionX h q x)) B(E).X.val ∧
        Function.Semiconj u (X.action (of (ofAdd y))) B(E).F.val := by
  rw [Operators.mem_intertwiners_iff, and_comm]
  unfold Function.Semiconj
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, connectionSectionsEquiv_X,
    connectionSectionsEquiv_F]
  rw [e(X).surjective.forall (p := fun m ↦
    u (X.action (o.projectionX h q x) m) = B(E).X.val (u m)),
    e(X).surjective.forall (p := fun m ↦ u (X.action (of (ofAdd y)) m) = B(E).F.val (u m))]

/-- The given map extends to a unique horizontal morphism exactly when
it intertwines the generators and takes each simultaneous bound into
the corresponding chart. -/
theorem existsUnique_hom_connection_app_eq_iff
    (u : X.carrier →ₗ[R] H(E)) :
    (∃! φ : C(X) ⟶ E, ∀ z, φ.hom.hom.hom.app U z = u (e(X) z)) ↔
      (Function.Semiconj u (X.action (o.projectionX h q x)) B(E).X.val ∧
        Function.Semiconj u (X.action (of (ofAdd y))) B(E).F.val) ∧
      ∀ i, Set.MapsTo u
        (if i = (0 : Fin 2) then {s | ∀ j, 0 < x (v j) → s ∈ X.step j (c j)}
        else {s | ∀ j, x (v j) < 0 → s ∈ X.step j (c j)}) (chartRange R M(E) i) := by
  refine Iff.trans ?_ (((torusHomEquiv R q hI C(X) E).existsUnique_val_eq_iff
    (u.comp e(X).toLinearMap)).trans ?_)
  · apply existsUnique_congr
    intro φ
    rw [torusHomEquiv_apply, LinearMap.ext_iff]
    simp only [LinearMap.restrictScalars_apply, Hom.appₗ_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  · rw [comp_connectionSectionsEquiv_mem_intertwiners_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    rw [← connectionSectionsEquiv_image_chartRange hq hu hb hy c hI X i,
      Set.mapsTo_image_iff]
    rfl

/-- Simultaneous bijectivity at the two ends suffices to recover the
connection, without assuming that the prescribed map is invertible. -/
theorem existsUnique_iso_connection_app_eq_iff
    (u : X.carrier →ₗ[R] H(E)) :
    (∃! φ : C(X) ≅ E, ∀ z, φ.hom.hom.hom.hom.app U z = u (e(X) z)) ↔
      (Function.Semiconj u (X.action (o.projectionX h q x)) B(E).X.val ∧
        Function.Semiconj u (X.action (of (ofAdd y))) B(E).F.val) ∧
      ∀ i, Set.BijOn u
        (if i = (0 : Fin 2) then {s | ∀ j, 0 < x (v j) → s ∈ X.step j (c j)}
        else {s | ∀ j, x (v j) < 0 → s ∈ X.step j (c j)}) (chartRange R M(E) i) := by
  refine Iff.trans ?_ (((torusIsoEquiv R q hI C(X) E).existsUnique_val_eq_iff
    (u.comp e(X).toLinearMap)).trans ?_)
  · apply existsUnique_congr
    intro φ
    rw [torusIsoEquiv_apply, LinearMap.ext_iff]
    simp only [LinearMap.restrictScalars_apply, Hom.appₗ_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  · rw [comp_connectionSectionsEquiv_mem_intertwiners_iff]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    rw [← connectionSectionsEquiv_image_chartRange hq hu hb hy c hI X i]
    exact Set.bijOn_comp_iff e(X).injective.injOn

end QPainleve.IntegralTorus.RayModule
