/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Tensor
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-! # The scalar extension functor on ray modules -/

public noncomputable section

open CategoryTheory Module Submodule TauCeti TensorProduct

namespace QPainleve.IntegralTorus.RayModule

universe u w s

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    [Finite ι] (S : Type s) [CommRing S] [Algebra R S] (hu : ∀ i, IsPrimitive (v i))
    {X Y : RayModule.{u, w} o h q v}

local notation "qS" => Units.map (algebraMap R S : R →* S) q

/-- Scalar extension acts on arbitrary filtered intertwiners. -/
@[expose] def baseChangeFunctor : RayModule.{u, w} o h q v ⥤
    RayModule.{s, max s w} o h qS v where
  obj X := X.baseChange S hu
  map {X Y} a := (isScalarExtension_baseChange S hu X).map (isScalarExtension_baseChange S hu Y) a
  map_id X := (isScalarExtension_baseChange S hu X).map_id
  map_comp {X Y Z} a b := by
    exact (isScalarExtension_baseChange S hu X).map_comp
      (isScalarExtension_baseChange S hu Y) (isScalarExtension_baseChange S hu Z) a b

local notation "F" => baseChangeFunctor (o := o) (h := h) (q := q) S hu

@[simp] theorem baseChangeFunctor_obj (X : RayModule.{u, w} o h q v) :
    (F).obj X = X.baseChange S hu := rfl

@[simp] theorem baseChangeFunctor_map_linear (a : X ⟶ Y) :
    ((F).map a).linear = a.linear.baseChange S := by
  apply (isScalarExtension_baseChange S hu X).isBaseChange.algHom_ext
  intro x
  change ((isScalarExtension_baseChange S hu X).map
    (isScalarExtension_baseChange S hu Y) a).linear _ = _
  rw [IsScalarExtension.map_linear_apply, TensorProduct.mk_apply,
    TensorProduct.mk_apply]
  exact (LinearMap.baseChange_tmul a.linear (1 : S) x).symm

instance : (F).Additive where
  map_add := IsScalarExtension.map_add _ _ _ _

@[simp↓] theorem baseChangeFunctor_map_smul (r : R) (a : X ⟶ Y) :
    (F).map (r • a) = algebraMap R S r • (F).map a :=
  IsScalarExtension.map_smul _ _ _ _

variable [Module.FaithfullyFlat R S]

instance : (F).Faithful where
  map_injective h := by
    apply hom_ext
    apply LinearMap.baseChange_injective (A := S)
    simpa only [baseChangeFunctor_map_linear] using! congrArg Hom.linear h

instance : (F).ReflectsIsomorphisms where
  reflects {X Y} a ha := by
    erw [isIso_iff, baseChangeFunctor_map_linear, LinearMap.baseChange_bijective_iff] at ha
    refine (isIso_iff a).mpr ⟨ha.1, fun i n ↦ ?_⟩
    apply Submodule.baseChange_injective (A := S)
    rw [Submodule.baseChange_map]
    exact ha.2 i n

end QPainleve.IntegralTorus.RayModule
