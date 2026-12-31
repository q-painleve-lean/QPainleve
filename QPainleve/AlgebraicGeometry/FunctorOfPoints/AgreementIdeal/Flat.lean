/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Basic
public import Mathlib.RingTheory.RingHom.Flat
import QPainleve.RingTheory.Flat.IdealDescent

/-! # Compatibility on the overlap of a flat cover -/

public section

open scoped TensorProduct

universe u v w

namespace CategoryTheory.Functor.IsAgreementIdeal

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A B : CommAlgCat.{v} R} {x y : F.obj A} {I : Ideal B} {f : A ⟶ B}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat

/-- An agreement ideal for the images of two points has equal extensions
along any two algebra maps agreeing on the original ring. -/
theorem map_eq_of_comp_eq
    (h : F.IsAgreementIdeal U (F.map f x) (F.map f y) I)
    {D : CommAlgCat.{v} R} {i j : B ⟶ D} (he : f ≫ i = f ≫ j) :
    I.map i.hom.toRingHom = I.map j.hom.toRingHom := by
  have hi := h.map i
  rw [← F.map_comp_apply, ← F.map_comp_apply, he, F.map_comp_apply, F.map_comp_apply] at hi
  exact hi.unique (h.map j)

/-- Over a flat extension the agreement ideal is extended from its
contraction, even when the map is not faithfully flat. -/
theorem map_comap_eq
    (h : F.IsAgreementIdeal U (F.map f x) (F.map f y) I) (hf : f.hom.toRingHom.Flat) :
    (I.comap f.hom.toRingHom).map f.hom.toRingHom = I := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (f.hom.commutes r).symm
  have : Module.Flat A B := hf
  let i : B ⟶ CommAlgCat.of R (B ⊗[A] B) := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let j : B ⟶ CommAlgCat.of R (B ⊗[A] B) :=
    CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars R)
  have he : f ≫ i = f ≫ j := CommAlgCat.hom_ext <| AlgHom.ext fun a ↦
    Algebra.TensorProduct.algebraMap_apply' (R := A) (A := B) (B := B) a
  exact I.map_comap_eq_of_map_includeLeft_le (R := A) (h.map_eq_of_comp_eq he).le

end CategoryTheory.Functor.IsAgreementIdeal
