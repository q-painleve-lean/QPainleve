/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Degree.Tensor
public import QPainleve.AlgebraicGeometry.VectorBundle.GenericFiber.LineTwist
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Tensor

/-! # Saturated degrees under the generic line twist -/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal Functor.LaxMonoidal AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {L E F : FiniteLocallyFreeSheaf X}

variable [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)
    (W : Submodule X.functionField ((genericFiber X).obj E).obj)

local notation "G" => genericFiber X

/-- The subspace transported by a line twist is the generic image of the twisted
saturated inclusion. -/
theorem genericFiberTensorOrderIso_eq_range (hL : L.rank (genericPoint X) = 1) :
    genericFiberTensorOrderIso E hL W =
      LinearMap.range ((G).map (L ◁ E.saturatedSubbundleι W hX)).hom.hom := by
  rw [← genericFiberTensorOrderIso_range hL, range_genericFiber_map_saturatedSubbundleι]

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- Saturation of the generic image under tensoring by a vector bundle has
degree given by the tensor product formula. -/
theorem degree_saturatedSubbundle_range_whiskerLeft (F : FiniteLocallyFreeSheaf X) :
    degree k ((F ⊗ E).saturatedSubbundle
      (LinearMap.range ((G).map (F ◁ E.saturatedSubbundleι W hX)).hom.hom) hX) =
      Module.finrank X.functionField W * degree k F +
        F.rank (genericPoint X) * degree k (E.saturatedSubbundle W hX) := by
  rw [← degree_congr k (whiskerLeftSaturatedIso hX W F), degree_tensor k hX,
    rank_saturatedSubbundle]

/-- The degree correction on each subspace is proportional to its dimension. -/
theorem degree_saturatedSubbundle_genericFiberTensorOrderIso (hL : L.rank (genericPoint X) = 1) :
    degree k ((L ⊗ E).saturatedSubbundle (genericFiberTensorOrderIso E hL W) hX) =
      degree k (E.saturatedSubbundle W hX) + Module.finrank X.functionField W * degree k L := by
  rw [genericFiberTensorOrderIso_eq_range hX, degree_saturatedSubbundle_range_whiskerLeft,
    hL, Nat.cast_one, one_mul, add_comm]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
