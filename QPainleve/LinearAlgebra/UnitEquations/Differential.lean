/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.UnitEquations.Solutions
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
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

/-- The linear map with an edge difference or a pinned coordinate in each row. -/
def differential : (ι → M) →ₗ[R] (E ⊕ D.pinned → M) :=
  LinearMap.pi (Sum.elim (fun e ↦ proj (D.dst e) - (D.weight e : R) • proj (D.src e))
    (fun i ↦ proj i.val))

@[simp] theorem differential_inl (x : ι → M) (e : E) :
    D.differential M x (.inl e) = x (D.dst e) - (D.weight e : R) • x (D.src e) := by rfl

@[simp] theorem differential_inr (x : ι → M) (i : D.pinned) :
    D.differential M x (.inr i) = x i.val := by rfl

theorem ker_differential : ker (D.differential M) = D.solutions M := by
  ext x
  simp [mem_ker, mem_solutions, funext_iff, Sum.forall, Subtype.forall, sub_eq_zero]

variable {M D} {N : Type*} [AddCommGroup N] [Module R N]

/-- Row evaluation commutes with tensoring the coefficient module. -/
theorem differential_piRightHom (D : UnitEquations ι E Rˣ) (z : N ⊗[R] (ι → M)) :
    D.differential (N ⊗[R] M) (piRightHom R R N _ z) =
      piRightHom R R N _ ((D.differential M).lTensor N z) := by
  unfold differential
  rw [piRightHom_lTensor_pi]
  funext j
  cases j <;> simp [piRightHom_apply_eq_lTensor_proj, lTensor_sub, lTensor_smul]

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
    induction z using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, Submodule.coe_add, h, h']
    | tmul v x =>
      funext i
      simp [p, f, t, e, piRight_apply]
  constructor
  · intro x y h
    apply t.injective
    apply Subtype.ext
    rw [← he, ← he, show f x = f y from h]
  · intro y
    have hy : p y.val ∈ D.solutions (N ⊗[R] M) := by
      rw [← ker_differential, mem_ker]
      change D.differential _ (piRightHom R R N _ y.val) = 0
      have hy' : (D.differential M).lTensor N y.val = 0 := y.property
      rw [differential_piRightHom, hy', map_zero]
    obtain ⟨z, hz⟩ := t.surjective ⟨_, hy⟩
    exact ⟨z, Subtype.ext (p.injective ((he z).trans (congrArg Subtype.val hz)))⟩

/-- For finite systems with projective coefficients the cokernel is projective,
so the rank condition holds over the coefficient ring itself. -/
theorem projective_cokernel [Finite E] [Module.Finite R M] [Module.Projective R M]
    (hs : D.Separated) :
    Module.Projective R ((E ⊕ D.pinned → M) ⧸ range (D.differential M)) :=
  (D.differential M).projective_quotient_range_of_forall_surjective_tensorKer_residueField
    fun p _ ↦ (bijective_tensorKer hs p.ResidueField p.ResidueField).surjective

end QPainleve.UnitEquations
