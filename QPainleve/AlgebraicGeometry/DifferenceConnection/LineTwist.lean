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
  let e := genericFiberFrame hL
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

section Frame

open WithRationalHom

variable (e : X.functionField ≃ₗ[X.functionField] ((genericFiber X).obj L.bundle).obj)
    (he : L.toFrobeniusModule.obj.frobenius (e 1) = e 1)

local notation "d(" M ")" => genericFiberTensorEquiv e (RationalDifferenceConnection.bundle M)

include he in
/-- Inserting a fixed frame of the generic line intertwines Frobenius. -/
theorem semiconj_frobenius_genericFiberTensorEquiv :
    Function.Semiconj d(E) E.toFrobeniusModule.obj.frobenius
      (L ⊗ E).toFrobeniusModule.obj.frobenius := by
  intro v
  erw [genericFiberTensorEquiv_apply, genericFiberTensorEquiv_apply,
    tensor_frobenius_tmul, he]

local notation "H" => toWithRationalHom σ

/-- A horizontal frame trivializes a line twist in the category with
rational morphisms. Its extension over the whole scheme is not required. -/
noncomputable def tensorIsoOfFrame (he : L.toFrobeniusModule.obj.frobenius (e 1) = e 1) :
    (H).obj E ≅ (H).obj (L ⊗ E) :=
  WithRationalHom.isoMk (ObjectProperty.isoMk _ (d(E)).toModuleIso)
    ((comm_iff_semiconj_frobenius _ _ _).mpr
      (semiconj_frobenius_genericFiberTensorEquiv L E e he))

@[simp] theorem fiberMap_tensorIsoOfFrame_hom :
    fiberMap (tensorIsoOfFrame L E e he).hom =
      ObjectProperty.homMk (d(E)).toModuleIso.hom := by
  rw [tensorIsoOfFrame, fiberMap_isoMk_hom]
  rfl

@[simp] theorem fiberMap_tensorIsoOfFrame_inv :
    fiberMap (tensorIsoOfFrame L E e he).inv =
      ObjectProperty.homMk (d(E)).toModuleIso.inv := by
  rw [tensorIsoOfFrame, fiberMap_isoMk_inv]
  rfl

theorem eq_tensorIsoOfFrame_iff (b : (H).obj E ≅ (H).obj (L ⊗ E)) :
    b = tensorIsoOfFrame L E e he ↔
      ∀ v, (fiberMap b.hom).hom v = (μ (G) L.bundle E.bundle).hom.hom (e 1 ⊗ₜ[K] v) := by
  constructor
  · rintro rfl v
    rw [fiberMap_tensorIsoOfFrame_hom]
    exact genericFiberTensorEquiv_apply e v
  · intro h
    apply Iso.ext
    apply WithRationalHom.hom_ext
    rw [fiberMap_tensorIsoOfFrame_hom]
    apply ObjectProperty.hom_ext
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦
      (h v).trans (genericFiberTensorEquiv_apply e v).symm)

open Functor.OplaxMonoidal Functor.Monoidal in
/-- The identification for a fixed frame is natural for all rational horizontal maps. -/
@[reassoc] theorem tensorIsoOfFrame_hom_naturality {D : RationalDifferenceConnection σ}
    (f : (H).obj E ⟶ (H).obj D) :
    f ≫ (tensorIsoOfFrame L D e he).hom =
      (tensorIsoOfFrame L E e he).hom ≫ (H).obj L ◁ f := by
  apply WithRationalHom.hom_ext
  erw [fiberMap_comp, fiberMap_comp, fiberMap_whiskerLeft]
  apply ObjectProperty.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have ht D := (eq_tensorIsoOfFrame_iff L D e he _).mp rfl
  change (fiberMap (tensorIsoOfFrame L D e he).hom).hom ((fiberMap f).hom v) =
    (μ (G) L.bundle D.bundle).hom.hom
      (((G).obj L.bundle ◁ fiberMap f).hom.hom
        ((δ (G) L.bundle E.bundle).hom.hom ((fiberMap (tensorIsoOfFrame L E e he).hom).hom v)))
  erw [ht D, ht E]
  have hid := congrArg (fun m ↦ m.hom.hom (e 1 ⊗ₜ[K] v)) (μ_δ (G) L.bundle E.bundle)
  change (δ (G) L.bundle E.bundle).hom.hom
    ((μ (G) L.bundle E.bundle).hom.hom (e 1 ⊗ₜ[K] v)) = e 1 ⊗ₜ[K] v at hid
  rw [hid]
  rfl

/-- Tensoring by a line with a horizontal rational frame is naturally
isomorphic to the identity when rational horizontal maps are allowed. -/
noncomputable def tensorLeftIsoOfFrame (he : L.toFrobeniusModule.obj.frobenius (e 1) = e 1) :
    𝟭 (WithRationalHom σ) ≅ tensorLeft ((H).obj L) :=
  NatIso.ofComponents (fun D ↦ tensorIsoOfFrame L D e he)
    (fun {D _} f ↦ tensorIsoOfFrame_hom_naturality L D e he f)

@[simp] theorem tensorLeftIsoOfFrame_hom_app (D : WithRationalHom σ) :
    (tensorLeftIsoOfFrame L e he).hom.app D = (tensorIsoOfFrame L D e he).hom := by rfl

@[simp] theorem tensorLeftIsoOfFrame_inv_app (D : WithRationalHom σ) :
    (tensorLeftIsoOfFrame L e he).inv.app D = (tensorIsoOfFrame L D e he).inv := by rfl

end Frame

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
