/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Flat.Fiber.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Testing flatness on geometric fibres -/

public section

open TensorProduct

universe u

variable {R : Type u} {B M S T : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [CommRing S] [Algebra R S] [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommGroup M] [Module B M]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Faithfully flat extension of the coefficient algebra detects flatness of
the corresponding scalar extension of an arbitrary module. -/
theorem Module.Flat.iff_flat_tensorProduct_map [Module.FaithfullyFlat S T] :
    Module.Flat (B ⊗[R] T) ((B ⊗[R] T) ⊗[B] M) ↔
      Module.Flat (B ⊗[R] S) ((B ⊗[R] S) ⊗[B] M) := by
  let F := B ⊗[R] S
  let G := B ⊗[R] T
  let ψ : F →ₐ[B] G := Algebra.TensorProduct.map (AlgHom.id B B) (IsScalarTower.toAlgHom R S T)
  let : Algebra F G := ψ.toAlgebra
  have : IsScalarTower B F G := .of_algebraMap_eq fun b ↦ (ψ.commutes b).symm
  have : Module.FaithfullyFlat F G :=
    RingHom.FaithfullyFlat.lTensor (S := B) B (f := IsScalarTower.toAlgHom R S T)
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact (equiv_iff (AlgebraTensorModule.cancelBaseChange B F G G M).symm).trans
    (iff_flat_tensorProduct F _ G)

/-- The fibrewise flatness criterion can be checked on geometric fibres. -/
theorem Module.Flat.of_flat_geometricFiber [Module R M] [IsScalarTower R B M]
    [Module.FinitePresentation B M] [Module.Flat R M]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Module.Flat (B ⊗[R] K) ((B ⊗[R] K) ⊗[B] M)) : Module.Flat B M := by
  apply of_flat_fiber (R := R)
  intro p hp
  exact (iff_flat_tensorProduct_map (S := p.ResidueField)
    (T := AlgebraicClosure p.ResidueField)).mp (h _)
