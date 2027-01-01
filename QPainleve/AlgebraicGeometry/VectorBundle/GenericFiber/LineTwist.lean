/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

/-! # Generic subspaces under a line twist -/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {L E F : FiniteLocallyFreeSheaf X}

local notation "K" => Scheme.functionField X
local notation "G" => genericFiber X

/-- A frame of the generic fiber of a line bundle identifies the generic fibers
before and after twisting. Only the induced map on subspaces is independent of the frame. -/
def genericFiberTensorEquiv (e : K ≃ₗ[K] ((G).obj L).obj)
    (E : FiniteLocallyFreeSheaf X) :
    ((G).obj E).obj ≃ₗ[K] ((G).obj (L ⊗ E)).obj :=
  (TensorProduct.lid K ((G).obj E).obj).symm.trans <|
    (TensorProduct.congr e (LinearEquiv.refl K ((G).obj E).obj)).trans
      (((finiteProjectiveModules K).ι.mapIso (μIso (G) L E)).toLinearEquiv)

/-- The chosen generic frame is inserted in the left tensor factor. -/
@[simp] theorem genericFiberTensorEquiv_apply (e : K ≃ₗ[K] ((G).obj L).obj)
    (v : ((G).obj E).obj) :
    genericFiberTensorEquiv e E v = (μ (G) L E).hom.hom (e 1 ⊗ₜ[K] v) := by
  rfl

/-- The generic identifications for a fixed frame are natural in the bundle. -/
theorem genericFiberTensorEquiv_naturality (e : K ≃ₗ[K] ((G).obj L).obj)
    (f : E ⟶ F) (v : ((G).obj E).obj) :
    genericFiberTensorEquiv e F (((G).map f).hom.hom v) =
      ((G).map (L ◁ f)).hom.hom (genericFiberTensorEquiv e E v) := by
  rw [genericFiberTensorEquiv_apply, genericFiberTensorEquiv_apply]
  have h := μ_natural_right (G) L f
  exact congrArg (fun g ↦ g.hom.hom (e 1 ⊗ₜ[K] v)) h

variable (hL : L.rank (genericPoint X) = 1)

/-- Twisting by a line induces an order isomorphism of generic subspaces.
Its value is characterized by tensoring with any nonzero vector of the generic line. -/
def genericFiberTensorOrderIso (E : FiniteLocallyFreeSheaf X) (hL : L.rank (genericPoint X) = 1) :
    Submodule K ((G).obj E).obj ≃o Submodule K ((G).obj (L ⊗ E)).obj :=
  Submodule.orderIsoMapComap (genericFiberTensorEquiv
    (LinearEquiv.ofFinrankEq K _ (by rw [Module.finrank_self, finrank_genericFiber, hL])) E)

variable (W : Submodule X.functionField ((genericFiber X).obj E).obj)

/-- A pure tensor with nonzero first factor belongs to the twisted subspace
exactly when the second factor belongs to the original subspace. -/
theorem μ_tmul_mem_genericFiberTensorOrderIso_iff {v : ((G).obj L).obj} (hv : v ≠ 0)
    (w : ((G).obj E).obj) :
    (μ (G) L E).hom.hom (v ⊗ₜ[K] w) ∈ genericFiberTensorOrderIso E hL W ↔ w ∈ W := by
  let e := LinearEquiv.ofFinrankEq K ((G).obj L).obj
    (by rw [Module.finrank_self, finrank_genericFiber, hL])
  obtain ⟨c, hc⟩ := e.surjective v
  have hn : c ≠ 0 := by rintro rfl; simp [← hc] at hv
  have he : v = c • e 1 := by rw [← hc, ← map_smul, smul_eq_mul, mul_one]
  rw [he, ← TensorProduct.smul_tmul', map_smul, Submodule.smul_mem_iff _ hn]
  change genericFiberTensorEquiv e E w ∈ W.map (genericFiberTensorEquiv e E).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

/-- All frames realize the same subspace correspondence. -/
theorem genericFiberTensorOrderIso_apply (e : K ≃ₗ[K] ((G).obj L).obj) :
    genericFiberTensorOrderIso E hL W = W.map (genericFiberTensorEquiv e E).toLinearMap := by
  ext y
  obtain ⟨w, rfl⟩ := (genericFiberTensorEquiv e E).surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    genericFiberTensorEquiv_apply]
  exact μ_tmul_mem_genericFiberTensorOrderIso_iff hL W (by simp) w

/-- Tensoring by a line preserves the dimension of every generic subspace. -/
@[simp] theorem finrank_genericFiberTensorOrderIso :
    Module.finrank K (genericFiberTensorOrderIso E hL W) = Module.finrank K W := by
  let e := LinearEquiv.ofFinrankEq K ((G).obj L).obj
    (by rw [Module.finrank_self, finrank_genericFiber, hL])
  rw [genericFiberTensorOrderIso_apply hL W e]
  exact LinearEquiv.finrank_map_eq _ _

/-- The subspace correspondence carries images to the images of the twisted maps. -/
theorem genericFiberTensorOrderIso_range (f : F ⟶ E) :
    genericFiberTensorOrderIso E hL (LinearMap.range ((G).map f).hom.hom) =
      LinearMap.range ((G).map (L ◁ f)).hom.hom := by
  let e := LinearEquiv.ofFinrankEq K ((G).obj L).obj
    (by rw [Module.finrank_self, finrank_genericFiber, hL])
  have hn : (genericFiberTensorEquiv e E).toLinearMap.comp ((G).map f).hom.hom =
      ((G).map (L ◁ f)).hom.hom.comp (genericFiberTensorEquiv e F).toLinearMap :=
    LinearMap.ext (genericFiberTensorEquiv_naturality e f)
  rw [genericFiberTensorOrderIso_apply hL _ e, ← LinearMap.range_comp, hn,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
