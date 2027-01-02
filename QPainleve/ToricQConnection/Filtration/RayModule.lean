/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The category of ray-filtered quantum torus modules on an affine base

This is the integral part of the local transverse construction. Neither
a transverse projection nor a witness to the diagonal condition is part of
an object. The index, flags on the grades and stability are not imposed.
Arrows are arbitrary filtration-preserving intertwiners.
-/

public noncomputable section

open CategoryTheory Module Submodule TauCeti

namespace QPainleve.IntegralTorus

universe u w

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {R : Type u} [CommRing R]

/-- A representation with exhaustive equivariant ray filtrations, finite projective
grades at zero, and a surjective diagonal with finite projective kernel at some cut. -/
structure RayModule (o : Orientation ℤ N (Fin 2)) (h : finrank ℤ N = 2)
    (q : Rˣ) (v : ι → N) where
  /-- The module of Laurent sections. -/
  carrier : ModuleCat.{w} R
  /-- The action of the entire quantum torus. -/
  action : OrientedTorus o h q →ₐ[R] Module.End R carrier
  /-- Integral filtrations, one per ray. -/
  step : ι → ℤ → Submodule R carrier
  antitone : ∀ i, Antitone (step i)
  exhaustive : ∀ i, ⨆ n, step i n = ⊤
  equivariant : ∀ i, IsRayEquivariant action (v i) (step i)
  finite : ∀ i, Module.Finite R ((step i 0).Subquotient (step i 1))
  projective : ∀ i, Module.Projective R ((step i 0).Subquotient (step i 1))
  exists_cut : ∃ d, Function.Surjective (filtrationDiagonal step d) ∧
    Module.Finite R (intersectionStep step d) ∧ Module.Projective R (intersectionStep step d)

namespace RayModule

variable {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    {X Y Z : RayModule.{u, w} o h q v}

/-- Intertwiners preserving all the integral steps. -/
@[ext]
structure Hom (X Y : RayModule.{u, w} o h q v) where
  /-- The underlying map of modules. -/
  linear : X.carrier →ₗ[R] Y.carrier
  intertwine : ∀ z, Function.Semiconj linear (X.action z) (Y.action z)
  mapsTo : ∀ i n, Set.MapsTo linear (X.step i n) (Y.step i n)

instance : Category (RayModule.{u, w} o h q v) where
  Hom := Hom
  id _ := ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ Set.mapsTo_id _⟩
  comp f g := ⟨g.linear.comp f.linear, fun z ↦ (g.intertwine z).comp_left (f.intertwine z),
    fun i n ↦ (g.mapsTo i n).comp (f.mapsTo i n)⟩
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] theorem hom_ext {f g : X ⟶ Y} (e : f.linear = g.linear) : f = g := Hom.ext e

@[simp] theorem id_linear (X : RayModule.{u, w} o h q v) :
    (𝟙 X : X ⟶ X).linear = LinearMap.id := (rfl)

@[simp] theorem comp_linear (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).linear = g.linear.comp f.linear := (rfl)

/-- Describe the same Hom set using a common translation on each ray. -/
def homEquiv (X Y : RayModule.{u, w} o h q v) (c : ι → ℤ) :
    (X ⟶ Y) ≃ {g : X.carrier →ₗ[R] Y.carrier //
      (∀ z, Function.Semiconj g (X.action z) (Y.action z)) ∧
      ∀ i n, Set.MapsTo g (X.step i (c i + n)) (Y.step i (c i + n))} where
  toFun f := ⟨f.linear, f.intertwine, fun i n ↦ f.mapsTo i (c i + n)⟩
  invFun g := ⟨g.val, g.property.1, fun i n ↦ by
    simpa only [add_sub_cancel] using g.property.2 i (n - c i)⟩
  left_inv _ := hom_ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem homEquiv_apply (c : ι → ℤ) (f : X ⟶ Y) :
    (X.homEquiv Y c f).val = f.linear := by rfl

@[simp] theorem homEquiv_symm_apply (c : ι → ℤ) (g) :
    ((X.homEquiv Y c).symm g).linear = g.val := by rfl

scoped instance finite_intersectionStep_choose (X : RayModule.{u, w} o h q v) :
    Module.Finite R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.1

scoped instance projective_intersectionStep_choose (X : RayModule.{u, w} o h q v) :
    Module.Projective R (intersectionStep X.step X.exists_cut.choose) :=
  X.exists_cut.choose_spec.2.2

end RayModule

end QPainleve.IntegralTorus
