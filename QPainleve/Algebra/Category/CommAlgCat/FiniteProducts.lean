/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Adjunction.Limits
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.Algebra.Category.CommAlgCat.Limits
import TauCeti.CategoryTheory.Limits.Types.Products

/-! # Testing finite products on the standard product of algebras -/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

/-- Finite product projections jointly detect equality of sections, including
the empty family over the zero ring. -/
def InjectivePiMap (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) : Prop :=
  ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
    (π : ∀ i, C ⟶ B i), Function.Bijective (fun (x : C) i ↦ (π i).hom x) →
      Function.Injective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x

/-- Characterize `InjectivePiMap` on arbitrary finite product presentations. -/
theorem injectivePiMap_iff : InjectivePiMap F ↔
    ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
      (π : ∀ i, C ⟶ B i), Function.Bijective (fun (x : C) i ↦ (π i).hom x) →
        Function.Injective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x :=
  Iff.rfl

/-- Preservation of finite products implies joint injectivity on projections. -/
theorem injectivePiMap_of_preservesFiniteProducts (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v)
    [PreservesFiniteProducts F] : InjectivePiMap F := by
  rw [injectivePiMap_iff]
  intro n B C π hπ
  exact ((opOp _ ⋙ F).bijective_pi_map_of_bijective
    (F := forget (CommAlgCat.{u} R)) (f := π) hπ).injective

/-- Sections on the factors of any finite product lift to a section on the product,
including the empty product over the zero ring. -/
def SurjectivePiMap (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v) : Prop :=
  ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
    (π : ∀ i, C ⟶ B i), Function.Bijective (fun (x : C) i ↦ (π i).hom x) →
      Function.Surjective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x

/-- Characterize `SurjectivePiMap` on arbitrary finite product presentations. -/
theorem surjectivePiMap_iff : SurjectivePiMap F ↔
    ∀ {n : ℕ} {B : Fin n → CommAlgCat.{u} R} {C : CommAlgCat.{u} R}
      (π : ∀ i, C ⟶ B i), Function.Bijective (fun (x : C) i ↦ (π i).hom x) →
        Function.Surjective fun (x : F.obj (op (op C))) i ↦ F.map (π i).op.op x :=
  Iff.rfl

/-- Preservation of finite products implies surjectivity on tuples of sections. -/
theorem surjectivePiMap_of_preservesFiniteProducts (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v)
    [PreservesFiniteProducts F] : SurjectivePiMap F := by
  rw [surjectivePiMap_iff]
  intro n B C π hπ
  exact ((opOp _ ⋙ F).bijective_pi_map_of_bijective
    (F := forget (CommAlgCat.{u} R)) (f := π) hπ).surjective

/-- A presheaf on affine schemes preserves finite products if the maps
induced by the projections of the standard finite product are bijective. -/
theorem preservesFiniteProducts_of_bijective_map_eval
    (h : ∀ {n : ℕ} (A : Fin n → CommAlgCat.{u} R),
      let D : CommAlgCat.{u} R := .of R (∀ i, A i)
      let p (i : Fin n) : D ⟶ A i := CommAlgCat.ofHom (Pi.evalAlgHom R (fun j ↦ A j) i)
      Function.Bijective fun (x : F.obj (op (op D))) i ↦ F.map (p i).op.op x) :
    PreservesFiniteProducts F := by
  refine ⟨fun n ↦ ⟨fun {K} ↦ ?_⟩⟩
  let A (i : Fin n) := (K.obj ⟨i⟩).unop.unop
  let D : CommAlgCat.{u} R := .of R (∀ i, A i)
  let p (i : Fin n) : D ⟶ A i := CommAlgCat.ofHom (Pi.evalAlgHom R (fun j ↦ A j) i)
  let U := unopUnop (CommAlgCat.{u} R) ⋙ forget₂ _ CommRingCat.{u} ⋙ forget CommRingCat
  have hc : PreservesLimit (Discrete.functor (K.obj ∘ Discrete.mk)) F := by
    let a := fun i ↦ (p i).op.op
    obtain ⟨hu⟩ := (Types.nonempty_isLimit_fan_iff_bijective
      (Fan.mk (U.obj (op (op D))) (fun i ↦ U.map (a i)))).mpr Function.bijective_id
    obtain ⟨hv⟩ := (Types.nonempty_isLimit_fan_iff_bijective
      (Fan.mk (F.obj (op (op D))) (fun i ↦ F.map (a i)))).mpr (h A)
    exact preservesLimit_of_preserves_limit_cone
      (isLimitOfIsLimitFanMkObj U (K.obj ∘ Discrete.mk) a hu)
      ((isLimitMapConeFanMkEquiv F _ a).symm hv)
  exact preservesLimit_of_iso_diagram F Discrete.natIsoFunctor.symm

end TauCeti.CommAlgCat
