/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.RayModule.Scalar
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Functor
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Basic
public import QPainleve.Algebra.Ring.Units

/-!
# Scalar automorphisms under transverse realization

Restriction to the torus identifies the action of the base on a
relative connection with scalar multiplication of ray morphisms.
Over a field, for a stable ray module of index one, this identifies
the entire automorphism group of its realization with the scalar units.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Module Submodule TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

namespace QPainleve.IntegralTorus.RayModule

universe u

section

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

variable (hv : Function.Injective v) {X Y : RayModule.{u, u} o h q v}

local notation "C(" X ")" => connection hq hu hb hy c hI X
local notation "e(" X "," Y ")" => connectionHomEquiv hq hu hb hy c hI hv X Y
local notation "G" => transverseFunctor hq hu hb hy c hI hv

/-- Scalar multiplication on sections agrees with the action of a
base scalar on the original connection. -/
@[simp] theorem connectionHomEquiv_scalarHom (X : RayModule.{u, u} o h q v) (r : R) :
    e(X,X) (scalarHom C(X) r) = r • 𝟙 X := by
  apply hom_ext
  rw [connectionHomEquiv_apply, scalarHom_hom, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, eqToHom_trans, eqToHom_refl, transverseMap_smul, transverseMap_id,
    smul_linear, id_linear]

@[simp] theorem connectionHomEquiv_symm_smul_id (X : RayModule.{u, u} o h q v) (r : R) :
    (e(X,X)).symm (r • 𝟙 X) = scalarHom C(X) r := by
  rw [Equiv.symm_apply_eq, connectionHomEquiv_scalarHom]

/-- Every morphism is compatible with scalar multiplication. -/
@[simp↓] theorem transverseFunctor_map_smul (r : R) (f : X ⟶ Y) :
    (G).map (r • f) = scalarHom ((G).obj X) r ≫ (G).map f := by
  have hid : (G).map (r • 𝟙 X) = scalarHom ((G).obj X) r := by
    rw [transverseFunctor_map, connectionHomEquiv_symm_smul_id, scalarHom_naturality,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← hid, ← Functor.map_comp, Linear.smul_comp, Category.id_comp]

/-- The bijection on automorphisms sends each scalar unit to the
corresponding automorphism of the relative difference connection. -/
@[simp] theorem transverseFunctor_mapAut_unitsEquivAut
    (he : Function.Bijective (algebraMap R (CategoryTheory.End X))) (r : Rˣ) :
    (G).mapAut X (Aut.unitsEquivAut he r) = scalarAut ((G).obj X) R r := by
  apply Aut.ext
  apply Iso.ext
  change (G).map _ = _
  rw [Aut.unitsEquivAut_apply_asIso_hom, transverseFunctor_map_smul, (G).map_id, Category.comp_id,
    scalarAut_hom]

end

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {R : Type u} [Field R]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}

variable [Finite ι] (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

variable (hv : Function.Injective v) {X : RayModule.{u, u} o h q v}
    (hX : IsIndexStable X.action (fun i ↦ X.step i 0))
    (hi : (filtrationDiagonal X.step 0).index = 1)

local notation "G" => transverseFunctor hq hu hb hy c hI hv
local notation "h∞" => Units.not_isOfFinOrder_of_isUnit_pow_sub_one q hq

include hX hi in
/-- Every automorphism of the transverse realization of a stable index-one
ray module over a field comes from a unique unit of that field. -/
theorem bijective_scalarAut_transverseFunctor :
    Function.Bijective (scalarAut ((G).obj X) R) := by
  have hEnd := bijective_algebraMap_end h∞ hu hX hi
  have he : Function.Bijective ((G).mapAut X) :=
    ((fullyFaithfulTransverseFunctor hq hu hb hy c hI hv).autMulEquivOfFullyFaithful X).bijective
  rw [← funext (transverseFunctor_mapAut_unitsEquivAut hq hu hb hy c hI hv hEnd)]
  exact he.comp (Aut.unitsEquivAut hEnd).bijective

end QPainleve.IntegralTorus.RayModule
