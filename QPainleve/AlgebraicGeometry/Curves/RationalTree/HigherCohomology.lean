/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
import QPainleve.AlgebraicGeometry.Cohomology.CartierPairing
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology

/-! # Vanishing in positive degrees on a rational tree -/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))]
  {L : InvertibleSheaf X} {I : X.IdealSheafData} {d : ℕ}

/-- A line bundle of nonnegative degree on every component of a rational tree
has no positive cohomology after extension by zero to the ambient scheme. -/
theorem subsingleton_cohomology_succ (h : HasNonnegativeTreeDegree k L I d) (n : ℕ) :
    Subsingleton (Cohomology (L.obj ⊗ I.pushforwardSubscheme) (n + 1)) := by
  cases n with
  | zero => exact h.subsingleton_cohomology_one
  | succ n =>
    induction h with
    | @line I _ f _ hd =>
      let e := I.cohomologyTensorPushforwardSubschemeEquivTwistingSheaf f L (n + 2)
      exact e.toEquiv.subsingleton_congr.mpr <|
        (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by rw [hd]; simp; omega) (Nat.succ_pos _)
    | @union I J _ _ _ _ _ hi hj =>
      have : PreservesLimits (tensorLeft L.obj) :=
        SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
      let S := (mayerVietoris I J).map (tensorLeft L.obj)
      have hs : S.ShortExact := (shortExact_mayerVietoris I J).map_of_exact _
      have hm : Subsingleton (Cohomology S.X₂ (n + 2)) :=
        (cohomologyTensorBiprodLinearEquiv k L.obj I.pushforwardSubscheme
          J.pushforwardSubscheme _).injective.subsingleton
      have hp : Subsingleton (Cohomology S.X₃ (n + 1)) := by
        have := subsingleton_cohomology_succ_of_isAffineHom
          ((I ⊔ J).subscheme ↘ Spec (.of k))
          ((Scheme.Modules.pullback (I ⊔ J).subschemeι).obj L.obj) n
        exact ((I ⊔ J).cohomologyTensorRestrictionEquiv k L _).injective.subsingleton
      exact TauCeti.subsingleton_of_exact (exact_cohomologyδ_cohomologyMap hs (n + 1) (n + 2) rfl)

end AlgebraicGeometry.Scheme.IdealSheafData.HasNonnegativeTreeDegree
