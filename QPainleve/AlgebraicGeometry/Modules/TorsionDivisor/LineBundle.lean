/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Tensor
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Cartier
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Cokernel

/-! # The divisor of a quotient of two line bundles -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} [IsIntegral X] (L K : InvertibleSheaf X)
    (φ : L.obj ⟶ K.obj) [Mono φ]

/-- The cokernel of an injection between line bundles has torsion support. -/
theorem genericPoint_notMem_stalkSupport_cokernel :
    genericPoint X ∉ (cokernel φ).stalkSupport := by
  rw [stalkSupport_eq_of_iso (L.cokernelIsoTensorPushforwardImageIdeal K φ),
    stalkSupport_tensor_of_isInvertible]
  exact ((L.tensorProduct K.dual).isEffectiveCartier_imageIdealSheaf
    (L.twistedToUnit K φ)).genericPoint_notMem_stalkSupport_pushforwardSubscheme

variable [IsNoetherian X]

/-- The cokernel cycle records the vanishing divisor of the map,
including all multiplicities. -/
theorem torsionDivisor_cokernel :
    (cokernel φ).torsionDivisor (L.genericPoint_notMem_stalkSupport_cokernel K φ) =
      ((L.tensorProduct K.dual).isEffectiveCartier_imageIdealSheaf
        (L.twistedToUnit K φ)).toCartierDivisor.toWeilDivisor := by
  have hI := (L.tensorProduct K.dual).isEffectiveCartier_imageIdealSheaf (L.twistedToUnit K φ)
  rw [torsionDivisor_eq_of_iso _ _ (L.cokernelIsoTensorPushforwardImageIdeal K φ),
    ← hI.torsionDivisor_pushforwardSubscheme]
  exact torsionDivisor_tensor_of_isInvertible _ _ _

/-- The class of the cokernel is the target class minus the source class. -/
theorem torsionClass_cokernel [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    (cokernel φ).torsionClass (L.genericPoint_notMem_stalkSupport_cokernel K φ) =
      Additive.ofMul (LineBundleClass.mk K / LineBundleClass.mk L) := by
  rw [torsionClass_def, L.torsionDivisor_cokernel K φ,
    Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor,
    Scheme.IdealSheafData.IsEffectiveCartier.toLineBundleClass_toCartierDivisor,
    mk_toInvertibleSheaf_imageIdealSheaf, LineBundleClass.mk_tensorProduct,
    ← LineBundleClass.inv_mk, mul_inv_rev, inv_inv, div_eq_mul_inv]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
