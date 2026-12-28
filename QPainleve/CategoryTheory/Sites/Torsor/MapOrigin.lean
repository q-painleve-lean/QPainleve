/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import TauCeti.CategoryTheory.Comma.Over.IteratedSlice

/-! # Origins of torsors on iterated slices -/

public section

open CategoryTheory Opposite

universe w

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type*} [Category* C] {S : C} {J : GrothendieckTopology C}
    {G : Sheaf (J.over S) GrpCat.{w}} {U V : Over S} (a : V ⟶ U) (P : Sheaf.Torsor (G.over U))

local notation "P₁" => P.restrict (J.over U.left) U.iteratedSliceBackward
local notation "P₂" => Sheaf.Torsor.restrict (J.over V.left) V.iteratedSliceBackward
  (Functor.obj (Sheaf.Torsor.overMapPullback a) P)
local notation "cmp" => Over.iteratedSliceBackwardNaturalityIso a
local notation "D" => Over.map a.left

/-- View an origin over the changed base as an origin over the original base. -/
def mapOrigin (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    (P₁).sheaf.obj.obj (op ((D).obj T)) :=
  P.sheaf.obj.map ((cmp).inv.app T).op p

/-- The slice comparison identifies origins bijectively on each test object. -/
def mapOriginEquiv (T : Over V.left) :
    (P₂).sheaf.obj.obj (op T) ≃ (P₁).sheaf.obj.obj (op ((D).obj T)) :=
  (P.sheaf.obj.mapIso ((cmp).app T).op).toEquiv.symm

/-- The forward comparison evaluates by changing the origin. -/
theorem mapOriginEquiv_apply (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    mapOriginEquiv a P T p = mapOrigin a P T p := by rfl

/-- The inverse comparison restricts along the forward map of iterated slices. -/
theorem mapOriginEquiv_symm_apply (T : Over V.left)
    (p : (P₁).sheaf.obj.obj (op ((D).obj T))) :
    (mapOriginEquiv a P T).symm p = P.sheaf.obj.map ((cmp).hom.app T).op p := by rfl

/-- Lift a changed origin back to the same test object. -/
@[simp↓] theorem mapOriginEquiv_symm_mapOrigin (T : Over V.left)
    (p : (P₂).sheaf.obj.obj (op T)) :
    (mapOriginEquiv a P T).symm (mapOrigin a P T p) = p :=
  (mapOriginEquiv a P T).symm_apply_apply p

/-- Changing the origin of a lift recovers the original point. -/
@[simp↓] theorem mapOrigin_mapOriginEquiv_symm (T : Over V.left)
    (p : (P₁).sheaf.obj.obj (op ((D).obj T))) :
    mapOrigin a P T ((mapOriginEquiv a P T).symm p) = p :=
  (mapOriginEquiv a P T).apply_symm_apply p

/-- The change of origin is restriction along the comparison of iterated slices. -/
theorem mapOrigin_def (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    mapOrigin a P T p = P.sheaf.obj.map ((cmp).inv.app T).op p := by rfl

/-- Restricting the origin commutes with changing the test object. -/
theorem mapOrigin_map {T T' : Over V.left} (b : T ⟶ T')
    (p : (P₂).sheaf.obj.obj (op T')) :
    mapOrigin a P T ((P₂).sheaf.obj.map b.op p) =
      (P₁).sheaf.obj.map ((D).map b).op (mapOrigin a P T' p) := by
  let α := (cmp).inv
  have h := congrArg (fun z ↦ P.sheaf.obj.map z.op) (α.naturality b).symm
  simp only [op_comp, Functor.map_comp] at h
  exact congrArg (fun r ↦ r p) h

local notation "G₁" => Functor.obj (U.iteratedSliceBackward.sheafPushforwardContinuous
  GrpCat (J.over U.left) (GrothendieckTopology.over (J.over S) U)) (G.over U)
local notation "G₂" => Functor.obj (V.iteratedSliceBackward.sheafPushforwardContinuous
  GrpCat (J.over V.left) (GrothendieckTopology.over (J.over S) V)) (G.over V)

/-- The comparison of origins is equivariant for the change of slice. -/
theorem mapOrigin_smul (T : Over V.left) (g : (G₂).obj.obj (op T))
    (p : (P₂).sheaf.obj.obj (op T)) :
    mapOrigin a P T (g • p) =
      (show (G₁).obj.obj (op ((D).obj T)) from (G.over U).obj.map ((cmp).inv.app T).op g) •
        mapOrigin a P T p :=
  P.map_smul ((cmp).inv.app T).op g p

section Identity

local notation "P₀" => restrict (J.over U.left) U.iteratedSliceBackward
  (Functor.obj (overMapPullback (𝟙 U)) P)

/-- Over the identity, changing origins is the torsor comparison followed by
restriction along the identity comparison of test objects. -/
theorem mapOrigin_id (T : Over U.left) (p : (P₀).sheaf.obj.obj (op T)) :
    mapOrigin (𝟙 U) P T p =
      (P₁).sheaf.obj.map (Over.homMk (𝟙 T.left) (by simp) :
        (Over.map (𝟙 U.left)).obj T ⟶ T).op
        (((overMapPullbackId G U).hom.app P).hom.hom.app (op (U.iteratedSliceBackward.obj T))
          p) := by
  let i := (Over.iteratedSliceBackwardNaturalityIso (𝟙 U)).inv.app T
  let j := (Over.mapId U).inv.app (U.iteratedSliceBackward.obj T)
  let c : (Over.map (𝟙 U.left)).obj T ⟶ T := Over.homMk (𝟙 T.left) (by simp)
  have he : i = U.iteratedSliceBackward.map c ≫ j := by
    apply Over.OverMorphism.ext
    apply Over.OverMorphism.ext
    simp [i, j, c]
  have h := congrArg (fun z ↦ P.sheaf.obj.map z.op p) he
  simp only [op_comp, Functor.map_comp] at h
  erw [overMapPullbackId_hom_app_hom_hom_app, mapOrigin_def]
  exact h

end Identity

section Composition

variable {W : Over S} (b : W ⟶ V)
local notation "P₃" => restrict (J.over W.left) W.iteratedSliceBackward
  (Functor.obj (overMapPullback (b ≫ a)) P)
local notation "ρ" => NatTrans.app (Iso.hom (overMapPullbackCompSymm G a b (b ≫ a) rfl)) P

/-- Two successive changes of origin agree with the composite after transporting
the torsor and rebracketing the composite test arrow. -/
theorem mapOrigin_comp (T : Over W.left) (p : (P₃).sheaf.obj.obj (op T)) :
    mapOrigin a P ((Over.map b.left).obj T)
      (mapOrigin b ((overMapPullback a).obj P) T
        ((ρ).hom.hom.app (op (W.iteratedSliceBackward.obj T)) p)) =
      (P₁).sheaf.obj.map (Over.homMk (𝟙 T.left) (by simp) :
        (Over.map a.left).obj ((Over.map b.left).obj T) ⟶ (Over.map (b ≫ a).left).obj T).op
          (mapOrigin (b ≫ a) P T p) := by
  let X := W.iteratedSliceBackward.obj T
  let c : (Over.map a).obj ((Over.map b).obj X) ⟶ (Over.map (b ≫ a)).obj X :=
    Over.homMk (𝟙 X.left) (by simp)
  let d : (Over.map a.left).obj ((Over.map b.left).obj T) ⟶ (Over.map (b ≫ a).left).obj T :=
    Over.homMk (𝟙 T.left) (by simp)
  let i := (Over.iteratedSliceBackwardNaturalityIso a).inv.app ((Over.map b.left).obj T)
  let j := (Over.iteratedSliceBackwardNaturalityIso b).inv.app T
  let k := (Over.iteratedSliceBackwardNaturalityIso (b ≫ a)).inv.app T
  have he : i ≫ (Over.map a).map j ≫ c = U.iteratedSliceBackward.map d ≫ k := by
    apply Over.OverMorphism.ext
    apply Over.OverMorphism.ext
    simp [i, j, k, c, d]
    rfl
  have h := congrArg (fun z ↦ P.sheaf.obj.map z.op p) he
  simp only [op_comp, Functor.map_comp] at h
  erw [overMapPullbackCompSymm_hom_app_hom_hom_app, mapOrigin_def, mapOrigin_def, mapOrigin_def]
  exact h

end Composition

variable {P} {Q : Sheaf.Torsor (G.over U)} (f : P ⟶ Q)
local notation "f₁" => Sheaf.Torsor.restrictMap (J.over U.left) U.iteratedSliceBackward f
local notation "f₂" => Sheaf.Torsor.restrictMap (J.over V.left) V.iteratedSliceBackward
  (CategoryTheory.Functor.map (Sheaf.Torsor.overMapPullback a) f)

/-- The comparison of origins is natural in morphisms of torsors. -/
theorem mapOrigin_naturality (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    mapOrigin a Q T ((f₂).hom.hom.app (op T) p) =
      (f₁).hom.hom.app (op ((D).obj T)) (mapOrigin a P T p) := by
  erw [Sheaf.Torsor.restrictMap_hom_hom_app, Sheaf.Torsor.restrictMap_hom_hom_app,
    Sheaf.Torsor.restrictMap_hom_hom_app]
  exact (NatTrans.naturality_apply f.hom.hom ((cmp).inv.app T).op p).symm

end CategoryTheory.Sheaf.Torsor
