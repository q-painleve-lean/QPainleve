/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import QPainleve.AlgebraicGeometry.VectorBundle.Tensor

/-! # Twisting vector bundles and tensoring opposite twists on the projective line -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "tensorIso" =>
  Proj.twistingSheaf.tensorObjIso (coord R) (coord_mem R) (iSup_basicOpen_coord_eq_top R)

/-- Tensoring on the right by any integer twist is an equivalence. -/
scoped instance tensorRightTwistingSheafIsEquivalence (n : ℤ) :
    (tensorRight (𝒪(n))).IsEquivalence := by
  let L : InvertibleSheaf (projectiveLine R) := ⟨𝒪(n), inferInstance⟩
  change (tensorRight L.obj).IsEquivalence
  infer_instance

/-- Twisting preserves local freeness and finiteness for any integer twist. -/
theorem isFiniteLocallyFree_tensor_twistingSheaf
    {M : (projectiveLine R).Modules} (hM : isFiniteLocallyFree (projectiveLine R) M) (n : ℤ) :
    isFiniteLocallyFree (projectiveLine R) (M ⊗ 𝒪(n)) :=
  isFiniteLocallyFree_tensor_line ⟨𝒪(n), inferInstance⟩ hM

/-- Two twisting sheaves whose degrees sum to zero tensor to the unit. -/
noncomputable def twistingSheafTensorIsoUnit {m n : ℤ} (h : m + n = 0) :
    𝒪(m) ⊗ 𝒪(n) ≅ 𝟙_ (projectiveLine R).Modules :=
  tensorIso m n ≪≫
    eqToIso (congrArg (fun d ↦ 𝒪(d)) h) ≪≫ (Proj.unitIsoTwistingSheafZero _).symm

@[simp] theorem twistingSheafTensorIsoUnit_hom {m n : ℤ} (h : m + n = 0) :
    (twistingSheafTensorIsoUnit R h).hom =
      (tensorIso m n).hom ≫ eqToHom (congrArg (fun d ↦ 𝒪(d)) h) ≫
        (Proj.unitIsoTwistingSheafZero 𝒜).inv := by rfl

@[simp] theorem twistingSheafTensorIsoUnit_inv {m n : ℤ} (h : m + n = 0) :
    (twistingSheafTensorIsoUnit R h).inv =
      (Proj.unitIsoTwistingSheafZero 𝒜).hom ≫ eqToHom (congrArg (fun d ↦ 𝒪(d)) h.symm) ≫
        (tensorIso m n).inv := by
  exact Category.assoc (Proj.unitIsoTwistingSheafZero 𝒜).hom
    (eqToHom (congrArg (fun d ↦ 𝒪(d)) h.symm)) (tensorIso m n).inv

end TauCeti.AlgebraicGeometry.projectiveLine
