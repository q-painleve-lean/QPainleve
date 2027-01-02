/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Span.ScalarTower

/-!
# Scalar extensions of ray modules

A comparison is specified on the original module. It carries the
monomial actions to the corresponding actions over the new ring and
its images generate the new filtration steps. This description allows
any realization of the target, including sections obtained by pullback.
-/

public section

open Module Submodule TauCeti Function
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus.RayModule

universe u w s t

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {S : Type s} [CommRing S] [Algebra R S]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {q' : Sˣ} {v : ι → L}
    {X : RayModule.{u, w} o h q v} {Y : RayModule.{s, t} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier}

/-- A realization of a scalar extension, with no choice of basis or cut.
The actions are compared on monomials, which make sense over both rings. -/
structure IsScalarExtension (X : RayModule.{u, w} o h q v)
    (Y : RayModule.{s, t} o h q' v) [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    (f : X.carrier →ₗ[R] Y.carrier) : Prop where
  parameter : algebraMap R S (q : R) = (q' : S)
  isBaseChange : IsBaseChange S f
  intertwine : ∀ m, Semiconj f (X.action (of m)) (Y.action (of m))
  step_eq : ∀ i n, Y.step i n = span S (f '' X.step i n)

namespace IsScalarExtension

theorem mapsTo (hf : IsScalarExtension X Y f) (i : ι) (n : ℤ) :
    Set.MapsTo f (X.step i n) (Y.step i n) :=
  fun _ hx ↦ Submodule.span_image_le_iff.mp (hf.step_eq i n).ge _ hx

/-- The identity comparison realizes extension over the original ring. -/
theorem id (X : RayModule.{u, w} o h q v) : IsScalarExtension X X LinearMap.id where
  parameter := rfl
  isBaseChange := IsBaseChange.ofEquiv (LinearEquiv.refl R X.carrier)
  intertwine _ _ := rfl
  step_eq _ _ := by simp

variable {T : Type*} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {q'' : Tˣ} {Z : RayModule o h q'' v} [Module R Z.carrier] [Module S Z.carrier]
    [IsScalarTower R S Z.carrier] [IsScalarTower R T Z.carrier] [IsScalarTower S T Z.carrier]
    {g : Y.carrier →ₗ[S] Z.carrier}

/-- Scalar extension in a tower is transitive and cancels on the right.
In particular the intermediate comparison need only be tested on
images from the bottom ring. -/
theorem comp_iff (hf : IsScalarExtension X Y f) :
    IsScalarExtension X Z ((g.restrictScalars R).comp f) ↔ IsScalarExtension Y Z g := by
  have hstep (i : ι) (n : ℤ) :
      span T (g '' Y.step i n) = span T (((g.restrictScalars R).comp f) '' X.step i n) := by
    rw [hf.step_eq, Submodule.span_image_span, Set.image_image]
    rfl
  have hq : algebraMap R T (q : R) = algebraMap S T (q' : S) := by
    rw [IsScalarTower.algebraMap_apply R S T, hf.parameter]
  constructor
  · intro H
    exact ⟨hq.symm.trans H.parameter, hf.isBaseChange.of_comp H.isBaseChange,
      fun m ↦ (hf.isBaseChange.semiconj_comp_iff (hf.intertwine m) g
        ((Z.action (of m)).restrictScalars S)).mp (H.intertwine m),
      fun i n ↦ (H.step_eq i n).trans (hstep i n).symm⟩
  · intro H
    exact ⟨hq.trans H.parameter, hf.isBaseChange.comp H.isBaseChange,
      fun m ↦ (H.intertwine m).comp_left (hf.intertwine m),
      fun i n ↦ (H.step_eq i n).trans (hstep i n)⟩

end IsScalarExtension

end QPainleve.IntegralTorus.RayModule
