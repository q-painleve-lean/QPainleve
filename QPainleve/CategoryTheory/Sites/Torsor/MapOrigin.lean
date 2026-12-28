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
