/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.BaseChange.Composition
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Maps on global sections in tensor coordinates

Let a square over `R → S` commute. When degree-zero cohomology commutes with the change
of base for the target, a morphism between pullbacks acts on the scalar extensions
of the original global sections. We compare this action along a tower of algebras.
-/

public noncomputable section

open CategoryTheory TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

/-- On an affine scheme, global sections of a quasi-coherent module commute with
arbitrary base change in the canonical degree-zero comparison. -/
theorem bijective_cohomologyBaseChange_zero_of_isAffine
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {t : Y ⟶ X} [IsAffine X]
    (h : IsPullback t (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    (M : X.Modules) [M.IsQuasicoherent] :
    Function.Bijective (cohomologyBaseChange h.toCommSq M 0) := by
  have := isIso_sectionsPullbackExtend_app h M (isAffineOpen_top X)
  exact bijective_cohomologyBaseChange_zero_of_isIso_sectionsPullbackExtend h.toCommSq M

end CategoryTheory.IsPullback

namespace CategoryTheory.CommSq

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {t : Y ⟶ X}
    (H : CommSq t (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.algebraMap R S))
    {M N : X.Modules}
    (hN : Function.Bijective (cohomologyBaseChange H N 0))

local notation "e(" M ")" => cohomologyZeroBaseLinearEquiv R X M

/-- The degree-zero cohomology action in global section coordinates. Only the target
comparison must be invertible. The morphism need not descend to the original scheme. -/
def tensorSectionsMap :
    ((pullback t).obj M ⟶ (pullback t).obj N) →ₗ[S]
      S ⊗[R] Γ(M, ⊤) →ₗ[S] S ⊗[R] Γ(N, ⊤) :=
  ((H.pullbackCohomologyMap 0 hN).compl₂ ((e(M)).symm.toLinearMap.baseChange S)).compr₂
    ((e(N)).toLinearMap.baseChange S)

/-- Convert the input to zeroth cohomology and the resulting class back to sections. -/
theorem tensorSectionsMap_apply (f : (pullback t).obj M ⟶ (pullback t).obj N)
    (v : S ⊗[R] Γ(M, ⊤)) :
    tensorSectionsMap H hN f v = (e(N)).toLinearMap.baseChange S
      (H.pullbackCohomologyMap 0 hN f ((e(M)).symm.toLinearMap.baseChange S v)) := by
  rfl

/-- Pullback on global sections extended by scalars, without a base change hypothesis. -/
def globalSectionsBaseChangeLinearMap (M : X.Modules) :
    S ⊗[R] Γ(M, ⊤) →ₗ[S] Γ((pullback t).obj M, ⊤) :=
  (cohomologyZeroBaseLinearEquiv S Y _).toLinearMap ∘ₗ cohomologyBaseChange H M 0 ∘ₗ
    (e(M)).symm.toLinearMap.baseChange S

/-- Compute the forward comparison via zeroth cohomology. -/
theorem globalSectionsBaseChangeLinearMap_apply (M : X.Modules) (v : S ⊗[R] Γ(M, ⊤)) :
    H.globalSectionsBaseChangeLinearMap M v =
      cohomologyZeroBaseLinearEquiv S Y _
        (cohomologyBaseChange H M 0 ((e(M)).symm.toLinearMap.baseChange S v)) := by
  rfl

/-- On a pure tensor the comparison scales the pullback of a section. -/
@[simp] theorem globalSectionsBaseChangeLinearMap_tmul (M : X.Modules) (s : S) (m : Γ(M, ⊤)) :
    H.globalSectionsBaseChangeLinearMap M (s ⊗ₜ[R] m) =
      HSMul.hSMul (β := Γ((pullback t).obj M, ⊤)) s (t.pullbackSections M ⊤ m) := by
  rw [globalSectionsBaseChangeLinearMap_apply, LinearMap.baseChange_tmul,
    cohomologyBaseChange_tmul, LinearEquiv.map_smul,
    t.cohomologyZeroBaseLinearEquiv_cohomologyPullback (R := R),
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]

/-- The underlying linear map of the comparison equivalence is the forward comparison. -/
@[simp]
theorem globalSectionsBaseChangeLinearEquiv_toLinearMap (M : X.Modules)
    (hM : Function.Bijective (cohomologyBaseChange H M 0)) :
    (globalSectionsBaseChangeLinearEquiv H M hM).toLinearMap =
      H.globalSectionsBaseChangeLinearMap M := by
  refine LinearMap.ext_one_tmul fun m ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, globalSectionsBaseChangeLinearEquiv_tmul,
    globalSectionsBaseChangeLinearMap_tmul]

/-- The bijective comparison acts by the forward comparison. -/
theorem globalSectionsBaseChangeLinearEquiv_apply (M : X.Modules)
    (hM : Function.Bijective (cohomologyBaseChange H M 0)) (v : S ⊗[R] Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H M hM v = H.globalSectionsBaseChangeLinearMap M v := by
  exact DFunLike.congr_fun (H.globalSectionsBaseChangeLinearEquiv_toLinearMap M hM) v

/-- The canonical comparison on sections agrees with base change on zeroth cohomology. -/
theorem globalSectionsBaseChangeLinearEquiv_baseChange_cohomologyZeroBaseLinearEquiv
    (v : S ⊗[R] Cohomology N 0) :
    globalSectionsBaseChangeLinearEquiv H N hN ((e(N)).toLinearMap.baseChange S v) =
      cohomologyZeroBaseLinearEquiv S Y _ (cohomologyBaseChange H N 0 v) := by
  simp only [globalSectionsBaseChangeLinearEquiv_apply, globalSectionsBaseChangeLinearMap_apply,
    ← LinearEquiv.coe_baseChange, LinearEquiv.baseChange_symm, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- The tensor action agrees with the geometric map on sections even when
base change fails for the source. -/
@[simp]
theorem globalSectionsBaseChangeLinearEquiv_tensorSectionsMap_eq_app
    (f : (pullback t).obj M ⟶ (pullback t).obj N) (v : S ⊗[R] Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H N hN (tensorSectionsMap H hN f v) =
      f.app ⊤ (H.globalSectionsBaseChangeLinearMap M v) := by
  rw [tensorSectionsMap_apply,
    globalSectionsBaseChangeLinearEquiv_baseChange_cohomologyZeroBaseLinearEquiv,
    CommSq.cohomologyBaseChange_pullbackCohomologyMap, cohomologyZeroBaseLinearEquiv_naturality,
    globalSectionsBaseChangeLinearMap_apply]

/-- In geometric coordinates the tensor action is the map on global sections. -/
theorem globalSectionsBaseChangeLinearEquiv_tensorSectionsMap
    (hM : Function.Bijective (cohomologyBaseChange H M 0))
    (f : (pullback t).obj M ⟶ (pullback t).obj N) (v : S ⊗[R] Γ(M, ⊤)) :
    globalSectionsBaseChangeLinearEquiv H N hN (tensorSectionsMap H hN f v) =
      f.app ⊤ (globalSectionsBaseChangeLinearEquiv H M hM v) := by
  rw [globalSectionsBaseChangeLinearEquiv_tensorSectionsMap_eq_app,
    globalSectionsBaseChangeLinearEquiv_apply]

@[simp]
theorem tensorSectionsMap_id :
    tensorSectionsMap H hN (𝟙 ((pullback t).obj N)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp only [tensorSectionsMap_apply, CommSq.pullbackCohomologyMap_id, LinearMap.id_apply,
    ← LinearEquiv.coe_baseChange, LinearEquiv.baseChange_symm, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]

/-- Composition of morphisms acts by composition of their tensor actions. -/
theorem tensorSectionsMap_comp {P : X.Modules}
    (hP : Function.Bijective (cohomologyBaseChange H P 0))
    (f : (pullback t).obj M ⟶ (pullback t).obj N)
    (g : (pullback t).obj N ⟶ (pullback t).obj P) :
    tensorSectionsMap H hP (f ≫ g) = tensorSectionsMap H hP g ∘ₗ tensorSectionsMap H hN f := by
  apply LinearMap.ext
  intro v
  simp only [tensorSectionsMap_apply, H.pullbackCohomologyMap_comp 0 hN, LinearMap.comp_apply,
    ← LinearEquiv.coe_baseChange, LinearEquiv.coe_toLinearMap, LinearEquiv.baseChange_symm,
    LinearEquiv.symm_apply_apply]

/-- When the morphism descends, the action is scalar extension of the original map. -/
@[simp]
theorem tensorSectionsMap_map_tmul (f : M ⟶ N) (s : S) (m : Γ(M, ⊤)) :
    tensorSectionsMap H hN ((pullback t).map f) (s ⊗ₜ[R] m) = s ⊗ₜ[R] f.app ⊤ m := by
  rw [tensorSectionsMap_apply, CommSq.pullbackCohomologyMap_map, LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, cohomologyZeroBaseLinearEquiv_naturality,
    LinearEquiv.apply_symm_apply]

variable {T : Type u} [CommRing T] [Algebra R T]
    {Z : Scheme.{u}} [Z.Over (Spec (.of T))] {a : Z ⟶ Y} {b : Z ⟶ X}
    (φ : S →ₐ[R] T)
    (K : CommSq a (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S)) (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (L : CommSq b (Z ↘ Spec (.of T)) (X ↘ Spec (.of R)) (Spec.algebraMap R T))

include K in
/-- Evaluation commutes with further scalar extension on every tensor. -/
theorem tensorSectionsMap_modulesPullHom (w : a ≫ t = b)
    (kN : Function.Bijective (cohomologyBaseChange L N 0))
    (f : (pullback t).obj M ⟶ (pullback t).obj N) (v : S ⊗[R] Γ(M, ⊤)) :
    tensorSectionsMap L kN (modulesPullHom f a b b w w) (φ.toLinearMap.rTensor _ v) =
      φ.toLinearMap.rTensor _ (tensorSectionsMap H hN f v) := by
  rw [tensorSectionsMap_apply, tensorSectionsMap_apply, LinearMap.rTensor_baseChange,
    ← LinearMap.rTensor_baseChange φ v, H.pullbackCohomologyMap_modulesPullHom_rTensor φ a K w L]

end CategoryTheory.CommSq
