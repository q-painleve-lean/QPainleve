/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Geometric
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Range
import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineSections
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Affine

/-! # Index stability by extension of the operators on affine sections -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {R : CommRingCat.{u}} {A : (Spec R).Modules} [MonObj A] [A.IsQuasicoherent]
    {I : Type*} (W : Mod (Spec R).Modules A) [W.X.IsQuasicoherent]
    {P : I → Subobject W.X} (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent)

local notation "op" => fun c : 𝟙_ (Spec R).Modules ⟶ A ↦ ModuleCat.Hom.hom
  (CategoryTheory.Functor.map moduleSpecΓFunctor (Mod.operator W c))
local notation "step" => fun i ↦ LinearMap.range (ModuleCat.Hom.hom
  (CategoryTheory.Functor.map moduleSpecΓFunctor (Subobject.arrow (P i))))

include hP

/-- On a field-valued point, testing all fibre operators is equivalent
to testing the scalar extensions of the operators on the original sections. -/
theorem isStableOn_specMap_iff_baseChange {K : Type u} [Field K] (φ : R ⟶ .of K) :
    let := φ.hom.toAlgebra
    IsStableOn (K := K) (moduleSpecΓFunctor (R := .of K))
      (((pullback (Spec.map φ)).mapMod A).obj W)
      (fun i ↦ pulled (Spec.map φ) (P i)) ↔
      Submodule.IsIndexStable (K := K) (fun c ↦ ((op) c).baseChange K)
        (fun i ↦ ((step) i).baseChange K) := by
  intro alg
  let e : (K ⊗[R] moduleSpecΓFunctor.obj W.X) ≃ₗ[K]
      moduleSpecΓFunctor.obj ((pullback (Spec.map φ)).obj W.X) :=
    (φ.moduleSpecΓPullbackIso W.X).toLinearEquiv
  let B := fun c : 𝟙_ (Spec R).Modules ⟶ A ↦ (moduleSpecΓFunctor.map
    (Mod.operator (((pullback (Spec.map φ)).mapMod A).obj W)
      (ε (pullback (Spec.map φ)) ≫ (pullback (Spec.map φ)).map c))).hom
  let Q := fun i ↦ LinearMap.range (moduleSpecΓFunctor.map (pulled (Spec.map φ) (P i)).arrow).hom
  have he (c) : Function.Semiconj e (((op) c).baseChange K) (B c) := by
    have h := Action.semiconj_moduleSpecΓPullback_operator W φ c
    dsimp only at h
    rw [← CommRingCat.Hom.moduleSpecΓPullbackIso_hom] at h
    exact h
  have hq (i) : (((step) i).baseChange K).map e.toLinearMap = Q i := by
    have := hP i
    change ((step) i |>.baseChange K).map (φ.moduleSpecΓPullbackIso W.X).hom.hom =
      LinearMap.range (moduleSpecΓFunctor.map (pulled (Spec.map φ) (P i)).arrow).hom
    rw [CommRingCat.Hom.moduleSpecΓPullbackIso_hom, pulled_eq_imageSubobject,
      range_moduleSpecΓFunctor_imageSubobject_arrow]
    exact φ.map_range_moduleSpecΓPullback (P i).arrow
  erw [isStableOn_iff]
  constructor
  · intro h
    have h' : Submodule.IsIndexStable (K := K) B Q := by
      erw [Submodule.isIndexStable_iff] at h ⊢
      intro V hb ht hv
      exact h V hb ht ((Action.mem_invtSubmodule_iff_pullback W φ V).mpr hv)
    apply h'.of_equiv e.symm
    · intro i
      erw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.symm_symm]
      exact hq i
    · intro c
      exact ⟨c, (he c).inverse_left e.symm_apply_apply e.apply_symm_apply⟩
  · intro h
    apply h.of_equiv e
    · intro i
      change (Q i).comap e.toLinearMap = _
      erw [← hq, Submodule.comap_map_eq_of_injective e.injective]
    · exact fun c ↦ ⟨_, he c⟩

/-- Geometric stability over an affine scheme is determined by the
operators and the step submodules over the base ring. Extend to each
algebraically closed field before taking invariant subspaces. -/
theorem geometricallyIndexStable_iff_baseChange :
    GeometricallyIndexStable W P ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        Submodule.IsIndexStable (K := K) (fun c ↦ ((op) c).baseChange K)
          (fun i ↦ ((step) i).baseChange K) := by
  rw [geometricallyIndexStable_iff]
  constructor
  · intro h K _ _ _
    let φ : R ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap R K)
    have H := (isStableOn_specMap_iff_baseChange W hP φ).mp (h _)
    have ha : φ.hom.toAlgebra = ‹Algebra R K› := toAlgebra_algebraMap
    rwa [ha] at H
  · intro h K _ _ x
    let := (Spec.preimage x).hom.toAlgebra
    rw [← Spec.map_preimage x]
    exact (isStableOn_specMap_iff_baseChange W hP (Spec.preimage x)).mpr (h K)

end AlgebraicGeometry.Scheme.Modules.Filtration
