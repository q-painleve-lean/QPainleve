/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.UnitEquations.Solutions
public import TauCeti.RingTheory.LocalProperties.Fiber.KernelBaseChange

/-!
# Constant rank of a separated system of unit equations

The equations give a linear map with one row per edge or pinned coordinate.
Its kernel commutes with arbitrary scalar extension, so its cokernel is
projective in the finite case.
-/

public noncomputable section

open TensorProduct TensorProduct.AlgebraTensorModule LinearMap

namespace QPainleve.UnitEquations

variable {ι E R : Type*} [CommRing R] (D : UnitEquations ι E Rˣ)
  (M : Type*) [AddCommGroup M] [Module R M]

variable {M D} {N : Type*} [AddCommGroup N] [Module R N]

/-- Row evaluation commutes with tensoring the coefficient module. -/
theorem differential_piRightHom (D : UnitEquations ι E Rˣ) (z : N ⊗[R] (ι → M)) :
    D.differential (N ⊗[R] M) (piRightHom R R N _ z) =
      piRightHom R R N _ ((D.differential M).lTensor N z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]
  | tmul v x =>
    funext j
    cases j <;> simp [tmul_sub, TensorProduct.tmul_smul]

variable [Finite ι]

/-- The canonical kernel comparison is bijective even for nonflat coefficients. -/
theorem bijective_tensorKer (hs : D.Separated) (S N : Type*) [CommRing S] [Algebra R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] :
    Function.Bijective ((D.differential M).tensorKer S N) := by
  classical
  let := Fintype.ofFinite ι
  let e := (LinearEquiv.ofEq _ _ (D.ker_differential M)).lTensor N
  let t := e.trans (tensorEquiv hs)
  let p := piRight R R N (fun _ : ι ↦ M)
  let f := (D.differential M).tensorKer S N
  have he (z : N ⊗[R] ker (D.differential M)) : p (f z).val = (t z).val := by
    rw [show t z = tensorEquiv hs (e z) from rfl, tensorEquiv_val]
    have hsub : (D.solutions M).subtype ∘ₗ
        (LinearEquiv.ofEq _ _ (D.ker_differential M)).toLinearMap =
        (ker (D.differential M)).subtype := rfl
    change p (f z).val = piRightHom R R N _ (((D.solutions M).subtype.lTensor N ∘ₗ
      (LinearEquiv.ofEq _ _ (D.ker_differential M)).toLinearMap.lTensor N) z)
    rw [← LinearMap.lTensor_comp, hsub]
    rw [show (f z).val = _ from LinearMap.tensorKer_coe S N (D.differential M) z]
    rfl
  let K := ker (TensorProduct.AlgebraTensorModule.lTensor S N (D.differential M))
  have hy (y : K) : p y.val ∈ D.solutions (N ⊗[R] M) := by
    rw [← ker_differential, mem_ker]
    change D.differential _ (piRightHom R R N _ y.val) = 0
    have hy' : (D.differential M).lTensor N y.val = 0 := y.property
    rw [differential_piRightHom, hy', map_zero]
  let g (y : K) : D.solutions (N ⊗[R] M) := ⟨p y.val, hy y⟩
  have hg : g ∘ f = ⇑t := funext fun z ↦ Subtype.ext (he z)
  exact Function.Bijective.of_comp_left (f := g) (g := f) (by rw [hg]; exact t.bijective)
    fun _ _ h ↦ Subtype.ext (p.injective (congrArg Subtype.val h))

/-- For finite systems with projective coefficients the cokernel is projective,
so the rank condition holds over the coefficient ring itself. -/
theorem projective_cokernel [Finite E] [Module.Finite R M] [Module.Projective R M]
    (hs : D.Separated) :
    Module.Projective R ((E ⊕ D.pinned → M) ⧸ range (D.differential M)) :=
  (D.differential M).projective_quotient_range_of_forall_surjective_tensorKer_residueField
    fun p _ ↦ (bijective_tensorKer hs p.ResidueField p.ResidueField).surjective

end QPainleve.UnitEquations
