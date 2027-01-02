/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint
public import QPainleve.AlgebraicGeometry.Modules.Subobject.BaseChange.Sections
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.Category.ModuleCat.Equivalence

/-! # Joint separation in affine coordinates -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {R : CommRingCat.{u}} {M : (Spec R).Modules} [M.IsQuasicoherent]

local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow U)))

/-- Geometric vanishing of the intersection of a family of quasi-coherent
subobjects over an affine base is the vanishing of the intersection recomputed
after each geometric scalar extension. No flatness assumption is made on the
map to the field. -/
theorem iInf_pulled_eq_bot_iff_baseChange {D : Type*} {U : D → Subobject M}
    (hU : ∀ d, (U d : (Spec R).Modules).IsQuasicoherent) :
    (∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Spec R),
      (⨅ d, pulled x (U d)) = ⊥) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        (⨅ d, (S (U d)).baseChange K) = ⊥ := by
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  have hsec : (∀ x : Spec (.of K) ⟶ Spec R, (⨅ d, pulled x (U d)) = ⊥) ↔
      ∀ x : Spec (.of K) ⟶ Spec R, (⨅ d, S (pulled x (U d))) = ⊥ := by
    refine forall_congr' fun x ↦ ?_
    let G := moduleSpecΓFunctor (R := CommRingCat.of K)
    have := moduleSpecΓFunctor_isEquivalence_of_subsingleton (R := .of K)
    rw [← (G.asEquivalence.symm.subobjectOrderIsoSubmodule ((pullback x).obj M)).injective.eq_iff]
    simp only [OrderIso.map_iInf, OrderIso.map_bot, Equivalence.subobjectOrderIsoSubmodule_apply]
    rfl
  exact hsec.trans (forall_iInf_range_pulled_eq_bot_iff hU (.of K))

/-- Separation of an arbitrary family of quasi-coherent subobjects over
algebraically closed fields implies separation over all fields. Only
containment is needed under extension to the closure. -/
theorem iInf_baseChange_eq_bot_of_iInf_pulled_eq_bot {D : Type*} {U : D → Subobject M}
    (hU : ∀ d, (U d : (Spec R).Modules).IsQuasicoherent)
    (h : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Spec R),
      (⨅ d, pulled x (U d)) = ⊥)
    (K : Type u) [Field K] [Algebra R K] : (⨅ d, (S (U d)).baseChange K) = ⊥ :=
  Submodule.iInf_baseChange_eq_bot_of_tower
    (U := fun d ↦ S (U d)) (Module.FaithfullyFlat.isPure_linearMap K (AlgebraicClosure K))
    ((iInf_pulled_eq_bot_iff_baseChange hU).mp h (AlgebraicClosure K))

variable {I : Type*} {P : I → ℤ → Subobject M}

/-- Joint separation of quasi-coherent steps over an affine base is the
vanishing of the intersection recomputed after each geometric scalar
extension. No flatness assumption is made on the map to the field. -/
theorem jointlySeparated_iff_baseChange
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent) :
    JointlySeparated P ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      (⨅ i, ⨅ n, (S (P i n)).baseChange K) = ⊥ := by
  simpa only [jointlySeparated_iff, iInf_prod] using
    iInf_pulled_eq_bot_iff_baseChange (U := fun x : I × ℤ ↦ P x.1 x.2) (fun x ↦ hP x.1 x.2)

/-- Separation over algebraically closed fields implies separation over
all fields. Only containment is needed under extension to the closure. -/
theorem JointlySeparated.iInf_baseChange_eq_bot (h : JointlySeparated P)
    (hP : ∀ i n, (P i n : (Spec R).Modules).IsQuasicoherent)
    (K : Type u) [Field K] [Algebra R K] : (⨅ i, ⨅ n, (S (P i n)).baseChange K) = ⊥ := by
  simpa only [iInf_prod] using iInf_baseChange_eq_bot_of_iInf_pulled_eq_bot
    (U := fun x : I × ℤ ↦ P x.1 x.2) (fun x ↦ hP x.1 x.2)
    (fun x ↦ iInf_prod.trans (jointlySeparated_iff.mp h x)) K

end AlgebraicGeometry.Scheme.Modules.Filtration
