/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Step.Basic
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Sections

/-! # Universal step separation in affine coordinates -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {R : CommRingCat.{u}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    {I : Type*} {P : I → ℤ → Subobject M}

local notation "F" i:arg n:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow (P i n))))

/-- On an exhaustive system, separation of each row after every change
of base is precisely the corresponding scalar-extension condition. -/
theorem ExhaustiveSteps.stepConditions_iff_baseChange (h : ExhaustiveSteps P) :
    StepConditions P ↔ ∀ (A : Type u) [CommRing A] [Algebra R A] i,
      (⨅ n, (F i n).baseChange A) = ⊥ := by
  refine ⟨fun H A _ _ i ↦ (forall_iInf_pulled_eq_bot_iff_baseChange (h.quasi i)).mp
    (fun _ f ↦ H.separated f i) A, fun H ↦ ⟨h, fun f i ↦ ?_⟩⟩
  exact (forall_iInf_pulled_eq_bot_iff_baseChange (h.quasi i)).mpr (fun A _ _ ↦ H A i) f

end AlgebraicGeometry.Scheme.Modules.Filtration
