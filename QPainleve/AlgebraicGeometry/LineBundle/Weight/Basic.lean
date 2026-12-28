/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Character.Basic
public import TauCeti.CategoryTheory.Comma.Over.IteratedSlice
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj

/-!
# Weight lines on torsors

A point of a diagonalizable group evaluates weights in global units. For a right
torsor written with the left action `g • p = p g⁻¹`, the character extending the
structure group is inverse evaluation. The inverse in the frame action cancels
it, so that translating the origin multiplies the frame by the weight itself.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Descent

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]

/-- Multiplicative evaluation of weights at sections, compatible with restriction. -/
@[ext] structure WeightEvaluation (G : Sheaf (J.over S) GrpCat.{u + 1}) (M : Type*) [Monoid M] where
  /-- Evaluation on each test scheme is multiplicative in both arguments. -/
  eval : ∀ T : Over S, G.obj.obj (op T) →* (M →* Γ(T.left, ⊤)ˣ)
  naturality : ∀ {T T' : Over S} (f : T ⟶ T') (g : G.obj.obj (op T')) (m : M),
    eval T (G.obj.map f.op g) m = Units.map f.left.appTop.hom.toMonoidHom (eval T' g m)

namespace WeightEvaluation

variable (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology)

/-- Restrict character evaluation to a test scheme using the equivalence of slice sites. -/
def overScheme (U : Over S) :
    WeightEvaluation ((U.iteratedSliceBackward.sheafPushforwardContinuous GrpCat.{u + 1}
      (J.over U.left) ((J.over S).over U)).obj (G.over U)) M where
  eval T := χ.eval ((Over.map U.hom).obj T)
  naturality f g m := χ.naturality ((Over.map U.hom).map f) g m

/-- A point on the slice has the same weights as the corresponding point over the base. -/
@[simp] theorem overScheme_eval (U : Over S) (T : Over U.left)
    (g : G.obj.obj (op ((Over.map U.hom).obj T))) :
    (χ.overScheme U).eval T g = χ.eval ((Over.map U.hom).obj T) g := by rfl

section Origins

variable {U V : Over S} (a : V ⟶ U) (m : M)

local notation "χ₁" => χ.overScheme U
local notation "χ₂" => χ.overScheme V
local notation "cmp" => Over.iteratedSliceBackwardNaturalityIso a
local notation "D" => Over.map a.left

local notation "G₁" => Functor.obj (U.iteratedSliceBackward.sheafPushforwardContinuous
  GrpCat (J.over U.left) (GrothendieckTopology.over (J.over S) U)) (G.over U)
local notation "G₂" => Functor.obj (V.iteratedSliceBackward.sheafPushforwardContinuous
  GrpCat (J.over V.left) (GrothendieckTopology.over (J.over S) V)) (G.over V)

/-- Restricting the acting group along the slice comparison preserves weights. -/
theorem eval_mapOrigin (T : Over V.left) (g : (G₂).obj.obj (op T)) :
    (χ₁).eval ((D).obj T) ((G.over U).obj.map ((cmp).inv.app T).op g) m =
      (χ₂).eval T g m := by
  erw [overScheme_eval, overScheme_eval]
  refine (χ.naturality ((cmp).inv.app T).left g m).trans ?_
  erw [Over.iteratedSliceBackwardNaturalityIso_inv_app_left_left, Hom.id_appTop]
  rfl

end Origins

/-- Inverse evaluation at a weight as a morphism to the lifted multiplicative group. -/
def character (m : M) :
    G ⟶ (sheafCompose (J.over S) GrpCat.uliftFunctor.{u + 1}).obj (GmGrp S J hJ) where
  hom :=
    { app := fun T ↦ GrpCat.ofHom <|
        MulEquiv.ulift.symm.toMonoidHom.comp <|
          (GmGrpObjEquiv (hJ := hJ) T.unop).toMonoidHom.comp <|
            invMonoidHom.comp ((MonoidHom.eval m).comp (χ.eval T.unop))
      naturality := by
        intro T T' f
        obtain ⟨T⟩ := T
        obtain ⟨T'⟩ := T'
        let a := f.unop
        ext g
        change ULift.up (GmGrpObjEquiv (hJ := hJ) T' (χ.eval T' (G.obj.map a.op g) m)⁻¹) =
          ULift.up ((GmGrp S J hJ).obj.map a.op
            (GmGrpObjEquiv T (χ.eval T g m)⁻¹))
        rw [χ.naturality, GmGrp_map_GmGrpObjEquiv, ← map_inv]
        rfl }

/-- The value at a point identifies the inverse character with its unit. -/
@[simp↓] theorem character_apply (m : M) (T : Over S) (g : G.obj.obj (op T)) :
    (χ.character hJ m).hom.app (op T) g =
      ULift.up (GmGrpObjEquiv (hJ := hJ) T (χ.eval T g m)⁻¹) := by rfl

/-- Weight multiplication corresponds to multiplication of characters on each section. -/
theorem character_mul (m n : M) (T : Over S) (g : G.obj.obj (op T)) :
    (χ.character hJ (m * n)).hom.app (op T) g =
      (χ.character hJ m).hom.app (op T) g * (χ.character hJ n).hom.app (op T) g := by
  simp only [character_apply, map_mul, mul_inv]
  rfl

/-- The neutral weight gives the trivial character. -/
theorem character_one (T : Over S) (g : G.obj.obj (op T)) :
    (χ.character hJ 1).hom.app (op T) g = 1 := by
  simp only [character_apply, map_one, inv_one]
  rfl

/-- A character is trivial at a section exactly when its weight evaluates to one. -/
@[simp↓] theorem character_eq_one_iff (m : M) (T : Over S) (g : G.obj.obj (op T)) :
    (χ.character hJ m).hom.app (op T) g = 1 ↔ χ.eval T g m = 1 := by
  rw [character_apply]
  change ULift.up (GmGrpObjEquiv (hJ := hJ) T (χ.eval T g m)⁻¹) = ULift.up 1 ↔ _
  rw [ULift.up.injEq, map_inv, inv_eq_one, map_eq_one_iff _ (MulEquiv.injective _)]

variable (hZ : zariskiTopology ≤ J) (m : M) (P : Sheaf.Torsor G)

/-- The line of weight `m` associated to the torsor, without a choice of origin. -/
abbrev weightLine : S.Modules :=
  characterLine hZ (χ.character hJ m) P

/-- The basis of the pulled back weight line selected by an origin over `T`. -/
abbrev weightFrame (T : Over S) (p : P.sheaf.obj.obj (op T)) :
    (pullback T.hom).obj (𝟙_ S.Modules) ≅
      (pullback T.hom).obj (χ.weightLine hJ hZ m P) :=
  characterFrame hZ (χ.character hJ m) P T p

/-- Translating the origin multiplies the weight frame by the evaluated unit. -/
@[simp] theorem weightFrame_smul (T : Over S) (g : G.obj.obj (op T)) (p : P.sheaf.obj.obj (op T)) :
    χ.weightFrame hJ hZ m P T (g • p) =
      asIso (globalSectionsSmul ((pullback T.hom).obj (𝟙_ S.Modules))
        ↑(χ.eval T g m)) ≪≫ χ.weightFrame hJ hZ m P T p := by
  rw [weightFrame, characterFrame_smul, character_apply]
  simp only [MulEquiv.symm_apply_apply, inv_inv]

end WeightEvaluation

open scoped CategoryTheory.MonObj
open TauCeti TauCeti.DiagonalizableGroup GrothendieckTopology

variable (J : GrothendieckTopology Scheme.{u}) [J.Subcanonical]

/-- The sheaf represented by the diagonalizable group with character group `M`
evaluates every weight on arbitrary test schemes over the affine base. -/
def diagonalizableWeightEvaluation (k : Type u) [CommRing k] (M : FGCommGrpCat.{u}) :
    WeightEvaluation (((J.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (groupScheme k M)) M where
  eval T := ((uliftYonedaGrpObjEquiv (groupScheme k M) (op T)).trans
    (schemePointsAlgΓMulEquiv M T)).toMonoidHom
  naturality {T T'} f g m := by
    simp only [MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply]
    rw [uliftYonedaGrpObjEquiv_map (J := J.over (Spec (CommRingCat.of k)))
      (groupScheme k M) f.op g]
    exact DFunLike.congr_fun (schemePointsAlgΓMulEquiv_precomp M f
      (uliftYonedaGrpObjEquiv (groupScheme k M) (op T') g)) m

/-- On sections this evaluation is the character of the represented point. -/
@[simp] theorem diagonalizableWeightEvaluation_eval (k : Type u) [CommRing k] (M : FGCommGrpCat.{u})
    (T : Over (Spec (CommRingCat.of k)))
    (g : (((J.over (Spec (CommRingCat.of k))).uliftYonedaGrp.{u + 1}).obj
      (groupScheme k M)).obj.obj (op T)) :
    (diagonalizableWeightEvaluation J k M).eval T g =
      schemePointsAlgΓMulEquiv M T (uliftYonedaGrpObjEquiv (groupScheme k M) (op T) g) := by
  rfl

end AlgebraicGeometry.Scheme.Modules
