/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Joint
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Sections

/-! # Joint separation in affine coordinates -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {R : CommRingCat.{u}} {M : (Spec R).Modules} [M.IsQuasicoherent]
    {I : Type*} {P : I → ℤ → Subobject M}

local notation "F" i:arg n:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow (P i n))))

/-- Joint separation of quasi-coherent steps over an affine base is the
vanishing of the intersection recomputed after each geometric scalar
extension. No flatness assumption is made on the map to the field. -/
theorem jointlySeparated_iff_baseChange
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent) :
    JointlySeparated P ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      (⨅ i, ⨅ n, (F i n).baseChange K) = ⊥ := by
  rw [jointlySeparated_iff_sections]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  simpa only [iInf_prod] using forall_iInf_range_pulled_eq_bot_iff
    (U := fun x : I × ℤ ↦ P x.1 x.2) (fun x ↦ hP x.1 x.2) (.of K)

/-- Separation over algebraically closed fields implies separation over
all fields. Only containment is needed under extension to the closure. -/
theorem JointlySeparated.iInf_baseChange_eq_bot (h : JointlySeparated P)
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent)
    (K : Type u) [Field K] [Algebra R K] : (⨅ i, ⨅ n, (F i n).baseChange K) = ⊥ := by
  let L := AlgebraicClosure K
  have hb : (⨅ x : I × ℤ, (F x.1 x.2).baseChange L) = ⊥ := by
    rw [iInf_prod]
    exact (jointlySeparated_iff_baseChange hP).mp h L
  simpa only [iInf_prod] using Submodule.iInf_baseChange_eq_bot_of_tower
    (U := fun x : I × ℤ ↦ F x.1 x.2) (Module.FaithfullyFlat.isPure_linearMap K L) hb

/-- On an exhaustive system, separation of each row after every change
of base is precisely the corresponding scalar-extension condition. -/
theorem ExhaustiveSteps.stepConditions_iff_baseChange (h : ExhaustiveSteps P) :
    StepConditions P ↔ ∀ (A : Type u) [CommRing A] [Algebra R A] i,
      (⨅ n, (F i n).baseChange A) = ⊥ := by
  refine ⟨fun H A _ _ i ↦ (forall_iInf_pulled_eq_bot_iff_baseChange (h.quasi i)).mp
    (fun _ f ↦ H.separated f i) A, fun H ↦ ⟨h, fun f i ↦ ?_⟩⟩
  exact (forall_iInf_pulled_eq_bot_iff_baseChange (h.quasi i)).mpr (fun A _ _ ↦ H A i) f

/-- A jointly surjective family of affine charts suffices to check
separation by scalar extension. Flatness of the charts is unnecessary. -/
theorem jointlySeparated_iff_forall_affine_baseChange {Y : Scheme.{u}} {N : Y.Modules}
    [N.IsQuasicoherent] {Q : I → ℤ → Subobject N} {J : Type*}
    {A : J → CommRingCat.{u}} (p : ∀ j, Spec (A j) ⟶ Y)
    (hp : ∀ y : Y, ∃ j, y ∈ Set.range (p j))
    (hQ : ∀ j i n, (pulled (p j) (Q i n) : (Spec (A j)).Modules).IsQuasicoherent) :
    JointlySeparated Q ↔ ∀ j (K : Type u) [Field K] [IsAlgClosed K] [Algebra (A j) K],
      (⨅ i, ⨅ n, (LinearMap.range
        (moduleSpecΓFunctor.map (pulled (p j) (Q i n)).arrow).hom).baseChange K) = ⊥ := by
  rw [jointlySeparated_iff_forall_pulled p hp]
  exact forall_congr' fun j ↦ jointlySeparated_iff_baseChange (hQ j)

end AlgebraicGeometry.Scheme.Modules.Filtration
