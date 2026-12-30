/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Graded cohomology over a semisimple ring -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (R : Type u) [Ring R] [IsSemisimpleRing R]

private theorem projective_of_isSemisimpleRing (M : ModuleCat.{v} R) : Projective M := by
  have := Module.projective_of_isSemisimpleRing R M
  infer_instance

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- Over a semisimple ring, including any division ring, morphisms between unbounded
complexes in the derived category are precisely homotopy classes of chain maps. -/
instance isEquivalence_Qh_of_isSemisimpleRing :
    (Qh (C := ModuleCat.{v} R)).IsEquivalence :=
  isEquivalence_Qh_of_forall_projective (projective_of_isSemisimpleRing R)

instance isEquivalence_ofGradedObject_of_isSemisimpleRing :
    (ofGradedObject (ModuleCat.{v} R)).IsEquivalence :=
  isEquivalence_ofGradedObject_of_forall_projective _ (projective_of_isSemisimpleRing R)

instance isEquivalence_gradedHomologyFunctor_of_isSemisimpleRing :
    (gradedHomologyFunctor (ModuleCat.{v} R)).IsEquivalence :=
  Functor.isEquivalence_of_comp_left (ofGradedObject (ModuleCat.{v} R)) _

end DerivedCategory
