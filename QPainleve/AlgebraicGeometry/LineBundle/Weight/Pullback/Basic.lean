/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Transport
public import QPainleve.CategoryTheory.Sites.Torsor.MapOrigin
public import QPainleve.AlgebraicGeometry.LineBundle.Frame.Pullback

/-!
# Pullback of weight lines

A section over the new base gives a section over the old base, on the same
test scheme. Comparing their frames identifies the new weight line with the
pullback of the old one. This identification respects products and evaluations.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open CategoryTheory.Sheaf.Torsor
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    {U V : Over S} (a : V ⟶ U) (P : Sheaf.Torsor (G.over U))

/-- All the weights of a torsor over the slice of a scheme. -/
abbrev weights (P : Sheaf.Torsor (G.over U)) : Discrete M ⥤ U.left.Modules :=
  (χ.overScheme U).weightFunctor hJ hZ
    (Sheaf.Torsor.restrict (J.over U.left) U.iteratedSliceBackward P)

local notation "F" => pullback a.left
local notation "χ₁" => χ.overScheme U
local notation "χ₂" => χ.overScheme V
local notation "P₁" => P.restrict (J.over U.left) U.iteratedSliceBackward
local notation "P₂" => Sheaf.Torsor.restrict (J.over V.left) V.iteratedSliceBackward
  (Functor.obj (Sheaf.Torsor.overMapPullback a) P)
local notation "D" => Over.map a.left

local notation "L" => WeightEvaluation.weightLine χ₁ hJ hZ
local notation "L'" => WeightEvaluation.weightLine χ₂ hJ hZ
local notation "b₁" => WeightEvaluation.weightFrame χ₁ hJ hZ
local notation "b₂" => WeightEvaluation.weightFrame χ₂ hJ hZ

variable (m : M)

private def pulledFrame (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    (frameSheaf ((F).obj (L m P₁)) hJ).obj.obj (op T) :=
  (frameSheafObjEquiv _ T).symm (asIso (compareFrame a.left T.hom
    (b₁ m P₁ ((D).obj T) (mapOrigin a P T p)).hom))

private theorem pulledFrame_map {T T' : Over V.left} (b : T ⟶ T')
    (p : (P₂).sheaf.obj.obj (op T')) :
    pulledFrame χ hJ hZ a P m T ((P₂).sheaf.obj.map b.op p) =
      (frameSheaf ((F).obj (L m P₁)) hJ).obj.map b.op (pulledFrame χ hJ hZ a P m T' p) := by
  apply (frameSheafObjEquiv _ T).injective
  apply Iso.ext
  rw [frameSheafObjEquiv_map_hom, pulledFrame, pulledFrame, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, asIso_hom, asIso_hom, mapOrigin_map, weightFrame,
    characterFrame_map_hom, pullHom_compareFrame]
  rfl

local notation "G₂" => Functor.obj (V.iteratedSliceBackward.sheafPushforwardContinuous
  GrpCat (J.over V.left) (GrothendieckTopology.over (J.over S) V)) (G.over V)

private theorem pulledFrame_smul (T : Over V.left) (g : (G₂).obj.obj (op T))
    (p : (P₂).sheaf.obj.obj (op T)) :
    pulledFrame χ hJ hZ a P m T (g • p) = (show (GmGrp V.left J hJ).obj.obj (op T) from
      (((χ₂).character hJ m).hom.app (op T) g).down) • pulledFrame χ hJ hZ a P m T p := by
  apply (frameSheafObjEquiv _ T).injective
  apply Iso.ext
  rw [character_apply, frameSheafObjEquiv_GmGrpObjEquiv_smul, inv_inv,
    pulledFrame, pulledFrame, Equiv.apply_symm_apply, Equiv.apply_symm_apply, asIso_hom,
    mapOrigin_smul, weightFrame_smul, Iso.trans_hom, asIso_hom, Iso.trans_hom, asIso_hom,
    asIso_hom, eval_mapOrigin]
  erw [compareFrame_smul]

/-- Pulling back a weight line agrees with forming it on the restricted torsor. -/
def weightPullbackIso : L' m P₂ ≅ (F).obj (L m P₁) :=
  characterLineIsoOfFrames hZ ((χ₂).character hJ m) P₂ (pulledFrame χ hJ hZ a P m)
    (fun b p ↦ pulledFrame_map χ hJ hZ a P m b p) (pulledFrame_smul χ hJ hZ a P m)

/-- On corresponding origins the weight comparison is the frame comparison. -/
@[reassoc (attr := simp)]
theorem frame_weightPullbackIso (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    (b₂ m P₂ T p).hom ≫ (pullback T.hom).map (weightPullbackIso χ hJ hZ a P m).hom =
      compareFrame a.left T.hom (b₁ m P₁ ((D).obj T) (mapOrigin a P T p)).hom := by
  have h := characterFrame_comp_isoOfFrames hZ ((χ₂).character hJ m) P₂
    (pulledFrame χ hJ hZ a P m) (fun b p ↦ pulledFrame_map χ hJ hZ a P m b p)
    (pulledFrame_smul χ hJ hZ a P m) T p
  rw [pulledFrame, Equiv.apply_symm_apply] at h
  exact congrArg Iso.hom h

local notation "W₁" => χ.weights hJ hZ P
local notation "W₂" => χ.weights hJ hZ (Functor.obj (Sheaf.Torsor.overMapPullback a) P)
local notation "c" => weightPullbackIso χ hJ hZ a P

/-- The weight comparisons form a natural isomorphism of the two functors on weights. -/
def weightPullback : W₂ ≅ W₁ ⋙ F := Discrete.natIso fun n ↦ c n.as

@[simp]
theorem weightPullback_hom_app (n : Discrete M) :
    (weightPullback χ hJ hZ a P).hom.app n = (c n.as).hom := by rfl

@[simp]
theorem weightPullback_inv_app (n : Discrete M) :
    (weightPullback χ hJ hZ a P).inv.app n = (c n.as).inv := by rfl

private theorem compareFrame_mul (n : M) (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    let q := mapOrigin a P T p
    let r (l : M) := compareFrame a.left T.hom (b₁ l P₁ ((D).obj T) q).hom
    frameTensor T.hom (r m) (r n) ≫ (pullback T.hom).map (μ F (L m P₁) (L n P₁)) ≫
      (pullback T.hom).map ((F).map ((χ₁).mulIso hJ hZ P₁ m n).hom) = r (m * n) := by
  intro q r
  exact (compareFrame_tensor_comp a.left T.hom (b₁ m P₁ ((D).obj T) q).hom
    (b₁ n P₁ ((D).obj T) q).hom ((χ₁).mulIso hJ hZ P₁ m n).hom).trans
      (congrArg (compareFrame a.left T.hom) ((χ₁).frame_mul hJ hZ P₁ m n ((D).obj T) q))

private theorem comparison_mul (n : M) :
    ((χ₂).mulIso hJ hZ P₂ m n).hom ≫ (c (m * n)).hom =
      ((c m).hom ⊗ₘ (c n).hom) ≫ μ F (L m P₁) (L n P₁) ≫
        (F).map ((χ₁).mulIso hJ hZ P₁ m n).hom := by
  refine Hom.ext_of_coversTop hJ _ _ (P₂).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  apply (cancel_epi (frameTensor T.hom (b₂ m P₂ T p).hom (b₂ n P₂ T p).hom)).mp
  simp only [Functor.map_comp]
  rw [← Category.assoc, frame_mul, frame_weightPullbackIso, ← Category.assoc,
    ← frameTensor_comp_pullback_map, frame_weightPullbackIso, frame_weightPullbackIso]
  exact (compareFrame_mul χ hJ hZ a P m n T p).symm

instance : NatTrans.IsMonoidal (weightPullback χ hJ hZ a P).hom where
  unit := by
    refine Hom.ext_of_coversTop hJ _ _ (P₂).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    erw [weightPullback_hom_app, comp_ε, weightFunctor_ε, weightFunctor_ε,
      Functor.map_comp, Functor.map_comp, (χ₂).frame_one hJ hZ P₂ T p, frame_weightPullbackIso,
      ← (χ₁).frame_one hJ hZ P₁ ((D).obj T) (mapOrigin a P T p), ← compareFrame_id,
      ← compareFrame_comp, Category.id_comp]
    rfl
  tensor n l := comparison_mul χ hJ hZ a P n.as l.as

-- With commutative weights the lax monoidal structure is inferred via the
-- braiding. Resolve the diamond here, before specializing to a dual lattice:
-- otherwise checking the instance unfolds the entire diagonalizable group.
instance (priority := 1100) {W : Type*} [CommMonoid W] (ψ : WeightEvaluation G W) :
    NatTrans.IsMonoidal (ψ.weightPullback hJ hZ a P).hom := by infer_instance

section Naturality

variable {P} {Q : Sheaf.Torsor (G.over U)} (f : P ⟶ Q)
local notation "f₁" => Sheaf.Torsor.restrictMap (J.over U.left) U.iteratedSliceBackward f
local notation "f₂" => Sheaf.Torsor.restrictMap (J.over V.left) V.iteratedSliceBackward
  (CategoryTheory.Functor.map (Sheaf.Torsor.overMapPullback a) f)

/-- The pullback comparison is natural in morphisms of torsors. -/
@[reassoc]
theorem weightPullbackIso_naturality :
    (((χ₂).transport hJ hZ).map f₂).app (.mk m) ≫ (weightPullbackIso χ hJ hZ a Q m).hom =
      (c m).hom ≫ (F).map ((((χ₁).transport hJ hZ).map f₁).app (.mk m)) := by
  refine characterLine_hom_ext hZ ((χ₂).character hJ m) P₂ _ _ fun T p ↦ ?_
  erw [Functor.map_comp, Functor.map_comp, ← Category.assoc, frame_transport_mk,
    frame_weightPullbackIso, ← Category.assoc, frame_weightPullbackIso, ← compareFrame_comp,
    frame_transport_mk, mapOrigin_naturality]
  rfl

end Naturality

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
