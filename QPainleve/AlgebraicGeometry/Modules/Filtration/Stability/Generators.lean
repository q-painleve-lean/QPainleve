/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Affine
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Affine

/-! # Index stability by homogeneous operators -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open scoped CategoryTheory.Obj TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {A : (Spec R).Modules} [A.IsQuasicoherent]
    {J : Type*} {L : J → (Spec R).Modules} [∀ j, (L j).IsQuasicoherent] (ι : ∀ j, L j ⟶ A)

namespace Filtration

variable [MonObj A] {I : Type*} (W : Mod (Spec R).Modules A)

local notation "op" c:arg => ModuleCat.Hom.hom
  (CategoryTheory.Functor.map moduleSpecΓFunctor (Mod.operator W c))

/-- After scalar extension to any division ring, index stability for a generating
family of the algebra agrees with index stability for all sections of the algebra. -/
theorem isIndexStable_baseChange_iff_of_iSup_imageSubobject_eq_top
    (hι : ⨆ j, imageSubobject (ι j) = ⊤)
    (K : Type*) [DivisionRing K] [Algebra R K]
    (Q : I → Submodule K (K ⊗[R] moduleSpecΓFunctor.obj W.X)) :
    Submodule.IsIndexStable (K := K) (fun c ↦ (op c).baseChange K) Q ↔
      Submodule.IsIndexStable (K := K)
        (fun p : Σ j, 𝟙_ (Spec R).Modules ⟶ L j ↦ (op (p.2 ≫ ι p.1)).baseChange K) Q := by
  rw [Submodule.isIndexStable_iff, Submodule.isIndexStable_iff]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  simp only [
    Action.forall_mem_invtSubmodule_baseChange_iff_of_iSup_imageSubobject_eq_top W ι hι K V,
    Sigma.forall]

variable [W.X.IsQuasicoherent] {P : I → Subobject W.X}

/-- On a field-valued point, testing fibre stability reduces to the scalar
extensions of operators coming from any generating family of the algebra. -/
theorem isStableOn_specMap_iff_of_iSup_imageSubobject_eq_top
    (hι : ⨆ j, imageSubobject (ι j) = ⊤)
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent)
    {K : Type u} [Field K] (φ : R ⟶ .of K) :
    let := φ.hom.toAlgebra
    IsStableOn (K := K) (moduleSpecΓFunctor (R := .of K))
      (((pullback (Spec.map φ)).mapMod A).obj W)
      (fun i ↦ pulled (Spec.map φ) (P i)) ↔
      Submodule.IsIndexStable (K := K)
        (fun p : Σ j, 𝟙_ (Spec R).Modules ⟶ L j ↦ (op (p.2 ≫ ι p.1)).baseChange K)
        (fun i ↦ (LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom).baseChange K) := by
  intro alg
  exact (isStableOn_specMap_iff_baseChange W hP φ).trans
    (isIndexStable_baseChange_iff_of_iSup_imageSubobject_eq_top ι W hι K _)

/-- If the algebra is generated as a module by the specified summands,
only the operators coming from the summands need to be tested. -/
theorem geometricallyIndexStable_iff_of_iSup_imageSubobject_eq_top
    (hι : ⨆ j, imageSubobject (ι j) = ⊤)
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    GeometricallyIndexStable W P ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        Submodule.IsIndexStable (K := K)
          (fun p : Σ j, 𝟙_ (Spec R).Modules ⟶ L j ↦ (op (p.2 ≫ ι p.1)).baseChange K)
          (fun i ↦ (LinearMap.range (moduleSpecΓFunctor.map (P i).arrow).hom).baseChange K) := by
  rw [geometricallyIndexStable_iff_baseChange W hP]
  exact forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    isIndexStable_baseChange_iff_of_iSup_imageSubobject_eq_top ι W hι K _

end Filtration

end AlgebraicGeometry.Scheme.Modules
