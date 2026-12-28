/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Identity
public import QPainleve.ToricQConnection.Moduli.BaseChange.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Elements

/-!
# Scalar extension over the affine parameter space

Objects of the base are commutative rings with a specified unit and
a tuple of unit-valued centres. Arrows are ring maps preserving this
data. This allows arbitrary specializations before imposing periodicity
or any root exclusions.
-/

public noncomputable section

open CategoryTheory Module TensorProduct

universe w u

namespace QPainleve.ToricQConnection

/-- Parameters of a trivialized affine fibre, functorial in the coefficient ring. -/
@[expose, implicit_reducible]
def affineParameters (ι : Type*) : CommRingCat.{w} ⥤ Type _ where
  obj R := Rˣ × (ι → Rˣ)
  map f := TypeCat.ofHom fun x ↦
    (Units.map f.hom.toMonoidHom x.1, Units.map f.hom.toMonoidHom ∘ x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

namespace affineParameters

open FilteredModule

variable {ι : Type*} {A B C : (affineParameters.{w} ι).Elements}

@[simp] theorem map_period (f : A ⟶ B) :
    Units.map (f.hom.hom : A.obj →* B.obj) A.val.1 = B.val.1 :=
  congrArg Prod.fst f.map_val

@[simp] theorem map_centers (f : A ⟶ B) :
    Units.map (f.hom.hom : A.obj →* B.obj) ∘ A.val.2 = B.val.2 :=
  congrArg Prod.snd f.map_val

variable {N : Type*} [AddCommGroup N] [Free ℤ N] [Fintype ι]
    (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (v : ι → N) (d : ι → ℤ)

/-- The affine groupoid over the specified period and centres. -/
abbrev fibre (A : (affineParameters.{w} ι).Elements) :=
  FilteredModule.{w, max w u} o hN v d A.val.1 A.val.2

/-- Extend the filtered representation along an arrow of the parameter space. -/
@[expose, implicit_reducible]
def extend (f : A ⟶ B) : fibre.{w, u} o hN v d A ⥤ fibre.{w, u} o hN v d B :=
  letI := f.hom.hom.toAlgebra
  baseChangeTo (map_period f) (map_centers f)

/-- Comparison over an identity arrow. -/
def extendId (A : (affineParameters.{w} ι).Elements) :
    extend.{w, u} o hN v d (𝟙 A) ≅ 𝟭 _ :=
  baseChangeId (o := o) (hN := hN) (v := v) (d := d) (q := A.val.1) (t := A.val.2)

/-- The direct extension maps to the iterated one by inserting the middle unit. -/
def extendComp (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (hk : f ≫ g = k) :
    extend.{w, u} o hN v d k ≅ extend o hN v d f ⋙ extend o hN v d g := by
  subst k
  letI := f.hom.hom.toAlgebra
  letI := g.hom.hom.toAlgebra
  letI := (f ≫ g).hom.hom.toAlgebra
  letI : IsScalarTower A.obj B.obj C.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (baseChangeComp (o := o) (hN := hN) (v := v) (d := d)
    (map_period f) (map_centers f) (map_period g) (map_centers g)).symm

section

variable (f : A ⟶ B) (g : B ⟶ C)
    (X : fibre.{w, u} o hN v d A)

/-- The natural map into the extended module, used to test equalities of arrows. -/
def includeVector (x : X.carrier) : ((extend o hN v d f).obj X).carrier :=
  letI := f.hom.hom.toAlgebra
  (1 : B.obj) ⊗ₜ[A.obj] x

/-- On the underlying tensor product this is the usual insertion of the unit. -/
theorem includeVector_def (x : X.carrier) :
    letI := f.hom.hom.toAlgebra
    includeVector o hN v d f X x = (1 : B.obj) ⊗ₜ[A.obj] x := (rfl)

/-- The original vectors generate the entire scalar extension. -/
theorem extend_hom_ext {Y : fibre.{w, u} o hN v d B}
    {a b : (extend o hN v d f).obj X ⟶ Y}
    (h : ∀ x, a.equiv (includeVector o hN v d f X x) =
      b.equiv (includeVector o hN v d f X x)) : a = b := by
  let := f.hom.hom.toAlgebra
  apply FilteredModule.Arrow.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.ext_one_tmul h

variable {X} {Y : fibre.{w, u} o hN v d A}

@[simp] theorem extend_map_includeVector (a : X ⟶ Y) (x : X.carrier) :
    ((extend o hN v d f).map a).equiv (includeVector o hN v d f X x) =
      includeVector o hN v d f Y (a.equiv x) := (rfl)

variable (X)

/-- The tensor unit constraint recovers each original vector. -/
@[simp] theorem lid_includeVector (x : X.carrier) :
    TensorProduct.lid A.obj X.carrier (includeVector o hN v d (𝟙 A) X x) = x := by
  change TensorProduct.lid A.obj X.carrier ((1 : A.obj) ⊗ₜ[A.obj] x) = x
  simp

/-- The identity comparison is the usual tensor unit constraint. -/
@[simp↓] theorem extendId_hom_app_equiv_apply (z : A.obj ⊗[A.obj] X.carrier) :
    ((extendId o hN v d A).hom.app X).equiv z = TensorProduct.lid A.obj X.carrier z :=
  baseChangeId_hom_app_equiv_apply X z

@[simp↓] theorem extendId_inv_app_equiv_apply (x : X.carrier) :
    ((extendId o hN v d A).inv.app X).equiv x = includeVector o hN v d (𝟙 A) X x :=
  baseChangeId_inv_app_equiv_apply X x

variable (k : A ⟶ C) (hk : f ≫ g = k)

/-- The composite comparison inserts a unit into the middle tensor factor. -/
@[simp↓] theorem extendComp_hom_app_includeVector (x : X.carrier) :
    ((extendComp o hN v d f g k hk).hom.app X).equiv (includeVector o hN v d k X x) =
      includeVector o hN v d g _ (includeVector o hN v d f X x) := by
  subst k
  let := f.hom.hom.toAlgebra
  let := g.hom.hom.toAlgebra
  let := (f ≫ g).hom.hom.toAlgebra
  let : IsScalarTower A.obj B.obj C.obj := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact baseChangeComp_inv_app_equiv_apply (map_period f) (map_centers f)
    (map_period g) (map_centers g) X ((1 : C.obj) ⊗ₜ[A.obj] x)

@[simp↓] theorem extendComp_inv_app_includeVector (x : X.carrier) :
    ((extendComp o hN v d f g k hk).inv.app X).equiv
      (includeVector o hN v d g _ (includeVector o hN v d f X x)) =
        includeVector o hN v d k X x := by
  rw [← extendComp_hom_app_includeVector o hN v d f g X k hk, ← comp_equiv_apply,
    Iso.hom_inv_id_app, id_equiv_apply]

end

end affineParameters

end QPainleve.ToricQConnection
