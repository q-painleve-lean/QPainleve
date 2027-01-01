/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Intertwiner
public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.LineTwist
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Tensor

/-! # Invariant subspaces after tensoring with a rank-one connection -/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (L E : RationalDifferenceConnection σ) (hL : L.bundle.rank (genericPoint X) = 1)

local notation "G" => genericFiber X
local notation "K" => Scheme.functionField X
local notation "T" => genericFiberTensorOrderIso (RationalDifferenceConnection.bundle E) hL

/-- Under the canonical correspondence on generic subspaces, a subspace is
invariant for the tensor connection exactly when it was invariant before the twist. -/
theorem mapsTo_frobenius_genericFiberTensorOrderIso_iff
    (W : Submodule X.functionField ((genericFiber X).obj E.bundle).obj) :
    Set.MapsTo (L ⊗ E).toFrobeniusModule.obj.frobenius ((T) W) ((T) W) ↔
      Set.MapsTo E.toFrobeniusModule.obj.frobenius W W := by
  let e := LinearEquiv.ofFinrankEq K ((G).obj L.bundle).obj
    (by rw [Module.finrank_self, finrank_genericFiber, hL])
  have hv : e 1 ≠ 0 := by simp
  have hn : L.toFrobeniusModule.obj.frobenius (e 1) ≠ 0 :=
    (map_ne_zero_iff _ L.frobenius_bijective.injective).mpr hv
  change (∀ z, z ∈ (T) W → (L ⊗ E).toFrobeniusModule.obj.frobenius z ∈ (T) W) ↔ _
  rw [(genericFiberTensorEquiv e E.bundle).surjective.forall]
  apply forall_congr'
  intro w
  rw [genericFiberTensorEquiv_apply]
  erw [tensor_frobenius_tmul L E, μ_tmul_mem_genericFiberTensorOrderIso_iff hL W hv,
    μ_tmul_mem_genericFiberTensorOrderIso_iff hL W hn]
  rfl

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsNormalScheme X] (hX : topologicalKrullDim X ≤ 1)

include hL in
/-- The nonpositive invariant degree test after a rank-one twist can be made
entirely on the original connection, by adding the rank times the line degree. -/
theorem hasNonpositiveInvariantDegrees_tensor_iff :
    (L ⊗ E).HasNonpositiveInvariantDegrees k hX ↔
      ∀ W : Submodule K ((G).obj E.bundle).obj,
        Set.MapsTo E.toFrobeniusModule.obj.frobenius W W → W ≠ ⊥ → W ≠ ⊤ →
          degree k (E.bundle.saturatedSubbundle W hX) +
            Module.finrank K W * degree k L.bundle ≤ 0 := by
  rw [hasNonpositiveInvariantDegrees_iff]
  erw [(T).surjective.forall]
  apply forall_congr'
  intro W
  erw [mapsTo_frobenius_genericFiberTensorOrderIso_iff L E hL W,
    degree_saturatedSubbundle_genericFiberTensorOrderIso hX W k hL]
  simp only [ne_eq, _root_.map_eq_bot_iff, _root_.map_eq_top_iff]

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
