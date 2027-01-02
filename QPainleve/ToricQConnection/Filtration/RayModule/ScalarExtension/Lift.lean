/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Basic
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import TauCeti.LinearAlgebra.Span.Basic

/-! # The universal property of a scalar extension of ray modules -/

public noncomputable section

open CategoryTheory Module Submodule TauCeti Function
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus.RayModule

universe u w s t

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {S : Type s} [CommRing S] [Algebra R S]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {q' : Sˣ} {v : ι → L}
    {X : RayModule.{u, w} o h q v} {Y : RayModule.{s, t} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier}
    {Z : RayModule.{s, t} o h q' v}

namespace IsScalarExtension

variable (hf : IsScalarExtension X Y f)

include hf in
/-- Morphisms out of an extension are determined on the original sections. -/
theorem hom_ext {a b : Y ⟶ Z} (h : ∀ x, a.linear (f x) = b.linear (f x)) : a = b :=
  RayModule.hom_ext (hf.isBaseChange.algHom_ext _ _ h)

variable [Module R Z.carrier] [IsScalarTower R S Z.carrier]

/-- Extend a map of sections respecting each monomial and filtration step. -/
def lift (g : X.carrier →ₗ[R] Z.carrier)
    (hi : ∀ m, Semiconj g (X.action (of m)) (Z.action (of m)))
    (hs : ∀ i n, Set.MapsTo g (X.step i n) (Z.step i n)) : Y ⟶ Z where
  linear := hf.isBaseChange.lift g
  intertwine := by
    apply (TwistedMonoidAlgebra.semiconj_iff_of _ _ _).mpr
    intro m
    rw [← hf.isBaseChange.semiconj_comp_iff (hf.intertwine m)]
    simpa only [Function.comp_def, hf.isBaseChange.lift_eq] using hi m
  mapsTo i n := by
    rw [hf.step_eq]
    change _ ≤ (Z.step i n).comap (hf.isBaseChange.lift g)
    rw [Submodule.span_image_le_iff]
    intro x hx
    rw [Submodule.mem_comap, hf.isBaseChange.lift_eq]
    exact hs i n hx

variable (g : X.carrier →ₗ[R] Z.carrier)
    (hi : ∀ m, Semiconj g (X.action (of m)) (Z.action (of m)))
    (hs : ∀ i n, Set.MapsTo g (X.step i n) (Z.step i n))

theorem lift_linear : (hf.lift g hi hs).linear = hf.isBaseChange.lift g := by rfl

@[simp] theorem lift_linear_apply (x : X.carrier) :
    (hf.lift g hi hs).linear (f x) = g x := by
  rw [lift_linear, hf.isBaseChange.lift_eq]

/-- Restriction to the original sections identifies the full Hom set
with filtered intertwiners linear over the original ring. -/
def homEquiv : (Y ⟶ Z) ≃ {g : X.carrier →ₗ[R] Z.carrier //
    (∀ m, Semiconj g (X.action (of m)) (Z.action (of m))) ∧
    ∀ i n, Set.MapsTo g (X.step i n) (Z.step i n)} where
  toFun a := ⟨(a.linear.restrictScalars R).comp f,
    fun m ↦ (a.intertwine _).comp_left (hf.intertwine m),
    fun i n ↦ (a.mapsTo i n).comp (hf.mapsTo i n)⟩
  invFun a := hf.lift a.val a.property.1 a.property.2
  left_inv a := by
    apply hf.hom_ext
    intro x
    rw [lift_linear_apply]
    rfl
  right_inv a := Subtype.ext (hf.isBaseChange.lift_comp a.val)

@[simp] theorem homEquiv_apply (a : Y ⟶ Z) :
    (hf.homEquiv a).val = (a.linear.restrictScalars R).comp f := by rfl

@[simp] theorem homEquiv_symm_apply (a) :
    (hf.homEquiv (Z := Z)).symm a = hf.lift a.val a.property.1 a.property.2 := by rfl

end IsScalarExtension

end QPainleve.IntegralTorus.RayModule
