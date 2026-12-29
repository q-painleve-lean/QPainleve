/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Retract
import TauCeti.CategoryTheory.Triangulated.ExtensionClosed
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-! # Perfect complexes supported away from a subset -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

variable (D : Set X)

/-- Perfect complexes whose cohomology is supported away from D. -/
def perfectAway : ObjectProperty (DerivedCategory X.Modules) :=
  fun K ↦ isPerfect X K ∧ Disjoint D (cohomologySupport K)

@[simp] theorem perfectAway_iff (K : DerivedCategory X.Modules) :
    perfectAway D K ↔ isPerfect X K ∧ Disjoint D (cohomologySupport K) := Iff.rfl

/-- Interior perfect complexes form the common kernel of the derived stalks
on D inside the perfect category. -/
theorem perfectAway_eq_inf_iInf_kernel :
    perfectAway D = isPerfect X ⊓ ⨅ x : D,
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x.val))
      (linearStalkFunctor x.val).mapDerivedCategory.kernel := by
  ext K
  rw [perfectAway_iff, Set.disjoint_left]
  simp only [Pi.inf_apply, inf_Prop_eq, iInf_apply, iInf_Prop_eq, Subtype.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact notMem_cohomologySupport_iff K x

instance : (perfectAway D).IsStableUnderRetracts := by
  rw [perfectAway_eq_inf_iInf_kernel]
  infer_instance

instance : (perfectAway D).IsTriangulated := by
  rw [perfectAway_eq_inf_iInf_kernel]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
