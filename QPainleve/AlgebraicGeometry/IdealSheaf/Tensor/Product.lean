/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Product
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-!
# Sections with values in a tensor ideal

A section of a finite locally free sheaf lifts through its tensor product with an ideal
sheaf exactly when the ideal contains the image of evaluation on the dual sheaf.
Multiplication of ideal sheaves induces an isomorphism from their tensor product
whenever one factor is the ideal of an effective Cartier divisor.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.IdealSheafData

open Opposite Scheme.Modules

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

/-- The inclusion of a product of ideal sheaves after tensoring with a module is the
successive inclusion of the two ideals. -/
@[reassoc]
theorem sheafMul_whiskerRight_comp_sheafι (M : X.Modules) :
    (α_ I.sheaf J.sheaf M).inv ≫ I.sheafMul J ▷ M ≫
        (I * J).sheafι ▷ M ≫ (λ_ M).hom =
      I.sheafι ▷ (J.sheaf ⊗ M) ≫ (λ_ (J.sheaf ⊗ M)).hom ≫
        J.sheafι ▷ M ≫ (λ_ M).hom := by
  let O := 𝟙_ X.Modules
  let i : J.sheaf ⟶ O := J.sheafι
  let j : I.sheaf ⟶ O := I.sheafι
  let k : (I * J).sheaf ⟶ O := (I * J).sheafι
  have hm : I.sheafMul J ≫ k = (j ⊗ₘ i) ≫ (λ_ O).hom :=
    I.sheafMul_sheafι J
  have h :=
    congrArg (fun g ↦ g ▷ M) hm
  simp only [comp_whiskerRight] at h
  calc
    _ = (α_ I.sheaf J.sheaf M).inv ≫ ((j ⊗ₘ i) ▷ M) ≫
          (λ_ O).hom ▷ M ≫ (λ_ M).hom := by
      exact congrArg ((α_ I.sheaf J.sheaf M).inv ≫ · ≫ (λ_ M).hom) h
    _ = _ := by
      simp only [tensorHom_def, comp_whiskerRight]
      monoidal

end AlgebraicGeometry.Scheme.IdealSheafData
