/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.CommAlgCat.Kernel
public import QPainleve.LinearAlgebra.Dual.Kernel.BaseChange
public import TauCeti.LinearAlgebra.SymmetricAlgebra.LinearPoints

/-!
# Solutions as linear points

A kernel after change of coefficients is the functor of linear points of the
cokernel of the transpose. The identification is linear over each test algebra,
including when extension of scalars does not preserve the original kernel.
-/

public noncomputable section

open CategoryTheory Module TensorProduct TauCeti TauCeti.SymmetricAlgebra

universe u v

namespace LinearMap

variable {R : Type u} [CommRing R] {M : Type v} {N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R M] [Projective R M] [Projective R N] (d : M →ₗ[R] N)

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- Identify the functor of solutions with the linear point functor. -/
def kerBaseChangeFunctorIsoLinearPoints :
    d.kerBaseChangeFunctor.{max u v} ≅ linearPoints R C :=
  NatIso.ofComponents (fun S ↦ (d.kerBaseChangeEquivLinearPoints S).toEquiv.toIso)
    fun f ↦ ConcreteCategory.ext_apply fun x ↦ LinearMap.ext fun c ↦
      (d.kerBaseChangeEquivLinearPoints_apply _ _ c).trans <|
        (d.kerBaseChangeEquivDualCokerDualMap_rTensor f.hom (x := x)
          (y := d.kerBaseChangeFunctor.map f x) rfl c).trans <|
        congrArg f.hom (d.kerBaseChangeEquivLinearPoints_apply _ x c).symm

@[simp]
theorem kerBaseChangeFunctorIsoLinearPoints_hom_app (S : CommAlgCat.{max u v} R)
    (x : ker (d.baseChange S)) :
    d.kerBaseChangeFunctorIsoLinearPoints.hom.app S x = d.kerBaseChangeEquivLinearPoints S x :=
  (rfl)

@[simp]
theorem kerBaseChangeFunctorIsoLinearPoints_inv_app (S : CommAlgCat.{max u v} R)
    (x : C →ₗ[R] S) :
    d.kerBaseChangeFunctorIsoLinearPoints.inv.app S x =
      (d.kerBaseChangeEquivLinearPoints S).symm x :=
  (rfl)

variable {M' : Type v} {N' : Type*} [AddCommGroup M'] [Module R M']
  [AddCommGroup N'] [Module R N'] [Module.Finite R M'] [Projective R M'] [Projective R N']
  (d' : M' →ₗ[R] N')
  (τ : d.kerBaseChangeFunctor.{max u v} ⟶ d'.kerBaseChangeFunctor)

local notation "C'" => (Dual R M' ⧸ range d'.dualMap)

/-- A natural transformation of solution sets that commutes with the
test-algebra scalars comes from a unique map on the dual cokernels.
In particular no separate additivity assumption is necessary. -/
theorem existsUnique_cokerDualMap_of_kerBaseChangeFunctor_smul
    (hτ : ∀ (S : CommAlgCat.{max u v} R) (s : S) (x : ker (d.baseChange S)),
      τ.app S (s • x) = s • (show ker (d'.baseChange S) from τ.app S x)) :
    ∃! g : C' →ₗ[R] C, ∀ (S : CommAlgCat.{max u v} R) (x : ker (d.baseChange S)),
      d'.kerBaseChangeEquivLinearPoints S (τ.app S x) =
        (d.kerBaseChangeEquivLinearPoints S x).comp g := by
  let σ := d.kerBaseChangeFunctorIsoLinearPoints.inv ≫ τ ≫
    d'.kerBaseChangeFunctorIsoLinearPoints.hom
  have hσ (S : CommAlgCat.{max u v} R) (p : C →ₗ[R] S) :
      σ.app S p = d'.kerBaseChangeEquivLinearPoints S
        (τ.app S ((d.kerBaseChangeEquivLinearPoints S).symm p)) :=
    (d'.kerBaseChangeFunctorIsoLinearPoints_hom_app S _).trans
      (congrArg (fun y ↦ d'.kerBaseChangeEquivLinearPoints S (τ.app S y))
        (d.kerBaseChangeFunctorIsoLinearPoints_inv_app S p))
  have hs : PreservesUniversalSMul R σ := by
    refine (preservesUniversalSMul_iff_linearPoints_smul R σ).mpr fun S s x ↦ ?_
    rw [hσ, hσ, map_smul, hτ, map_smul]
  refine (existsUnique_congr ?_).mp (existsUnique_linearMap_of_preservesUniversalSMul R σ hs)
  intro g
  constructor
  · intro h S x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h S)
      (d.kerBaseChangeEquivLinearPoints S x)
    rw [hσ, LinearEquiv.symm_apply_apply, linearPointsMap_app_apply] at e
    exact e
  · intro h
    refine NatTrans.ext (funext fun S ↦ ConcreteCategory.ext_apply fun x ↦ ?_)
    have e := h S ((d.kerBaseChangeEquivLinearPoints S).symm x)
    rw [LinearEquiv.apply_symm_apply] at e
    exact (hσ S x).trans (e.trans (linearPointsMap_app_apply R g S x).symm)

end LinearMap
