/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Evaluation
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import TauCeti.CategoryTheory.Comma.Over.IteratedSlice
import QPainleve.AlgebraicGeometry.LineBundle.Frame.Coherence
import QPainleve.AlgebraicGeometry.Sites.GlobalUnits

/-!
# Pullback of weight lines

A section over the new base gives a section over the old base, on the same
test scheme. Comparing their frames identifies the new weight line with the
pullback of the old one. This identification respects products and evaluations.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Multiplicative
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace AlgebraicGeometry.Scheme.Modules.WeightEvaluation

section Frames

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {L M : X.Modules} (e : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj L)

private def compareFrame :
    (pullback g).obj (𝟙_ Y.Modules) ⟶ (pullback g).obj ((pullback f).obj L) :=
  (η (pullback g) ≫ ε (pullback (g ≫ f))) ≫ e ≫ (pullbackComp g f).inv.app L

private instance [IsIso e] : IsIso (compareFrame f g e) := by
  unfold compareFrame
  infer_instance

private theorem compareFrame_id :
    compareFrame f g (𝟙 ((pullback (g ≫ f)).obj (𝟙_ X.Modules))) =
      (pullback g).map (ε (pullback f)) := by
  rw [compareFrame, Category.id_comp, Category.assoc, NatTrans.IsMonoidal.unit, comp_ε,
    Functor.Monoidal.η_ε_assoc]

private theorem compareFrame_comp (h : L ⟶ M) :
    compareFrame f g (e ≫ (pullback (g ≫ f)).map h) =
      compareFrame f g e ≫ (pullback g).map ((pullback f).map h) := by
  simp only [compareFrame, Category.assoc, NatTrans.naturality, Functor.comp_map]

private theorem compareFrame_smul (r : Γ(Z, ⊤)) :
    compareFrame f g (globalSectionsSmul _ r ≫ e) =
      globalSectionsSmul _ r ≫ compareFrame f g e := by
  rw [compareFrame, compareFrame, globalSectionsSmul_naturality_assoc, Category.assoc _ e]

private theorem compareFrame_tensor
    (e' : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj M) :
    compareFrame f g (frameTensor (g ≫ f) e e') =
      frameTensor g (compareFrame f g e) (compareFrame f g e') ≫
        (pullback g).map (μ (pullback f) L M) := by
  simp only [compareFrame, frameTensor_eq, Category.assoc, Functor.Monoidal.ε_η_assoc]
  rw [NatTrans.IsMonoidal.tensor, comp_μ, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc]

private theorem compareFrame_tensor_comp {N : X.Modules}
    (e' : (pullback (g ≫ f)).obj (𝟙_ X.Modules) ⟶ (pullback (g ≫ f)).obj M)
    (h : L ⊗ M ⟶ N) :
    frameTensor g (compareFrame f g e) (compareFrame f g e') ≫
      (pullback g).map (μ (pullback f) L M) ≫ (pullback g).map ((pullback f).map h) =
      compareFrame f g (frameTensor (g ≫ f) e e' ≫ (pullback (g ≫ f)).map h) := by
  rw [← Category.assoc, ← compareFrame_tensor, compareFrame_comp]

variable {Z' : Scheme.{u}} (b : Z' ⟶ Z) (g' : Z' ⟶ Y) (w : b ≫ g = g')

private theorem pullHom_compareFrame :
    pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ Y.Modules) (M₂ := (pullback f).obj L)
        (f₁ := g) (f₂ := g) (compareFrame f g e) b g' g' w w =
      compareFrame f g' (pullHom (F := modulesPseudofunctor) (M₁ := 𝟙_ X.Modules) (M₂ := L)
        (f₁ := g ≫ f) (f₂ := g ≫ f) e b (g' ≫ f) (g' ≫ f) (by rw [← w, Category.assoc])
        (by rw [← w, Category.assoc])) := by
  have v : b ≫ g ≫ f = g' ≫ f := by rw [← w, Category.assoc]
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := 𝟙_ Y.Modules) (M₂ := 𝟙_ X.Modules) (M₃ := (pullback f).obj L)
    (f₁ := g) (f₂ := g ≫ f) (f₃ := g) _ _ b g' (g' ≫ f) g' w v w).trans ?_
  unfold compareFrame
  simp only [pullback_η, pullback_ε]
  refine congrArg₂ (· ≫ ·) (pullHom_pullbackObjUnitIso g (g ≫ f) b g' (g' ≫ f) w v) ?_
  refine (Pseudofunctor.pullHom_comp (F := modulesPseudofunctor)
    (M₁ := 𝟙_ X.Modules) (M₂ := L) (M₃ := (pullback f).obj L)
    (f₁ := g ≫ f) (f₂ := g ≫ f) (f₃ := g) e _ b (g' ≫ f) (g' ≫ f) g' v v w).trans ?_
  refine congrArg (_ ≫ ·) ?_
  have h := Pseudofunctor.pullHom_mapComp'_hom (F := modulesPseudofunctor)
    f L g (g ≫ f) rfl b g' (g' ≫ f) w v
  simpa only [modulesPseudofunctor_mapComp'_hom_toNatTrans_app f g _ rfl,
    modulesPseudofunctor_mapComp'_hom_toNatTrans_app f g' _ rfl,
    pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.id_comp] using! h

end Frames

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {M : Type*} [Monoid M]
    (χ : WeightEvaluation G M) (hJ : J ≤ fpqcTopology) (hZ : zariskiTopology ≤ J)
    {U V : Over S} (a : V ⟶ U) (P : Sheaf.Torsor (G.over U))

local notation "F" => pullback a.left
local notation "χ₁" => χ.overScheme U
local notation "χ₂" => χ.overScheme V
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

/-- Restricting the origin commutes with changing the test scheme. -/
theorem mapOrigin_map {T T' : Over V.left} (b : T ⟶ T')
    (p : (P₂).sheaf.obj.obj (op T')) :
    mapOrigin a P T ((P₂).sheaf.obj.map b.op p) =
      (P₁).sheaf.obj.map ((D).map b).op (mapOrigin a P T' p) := by
  let α := (cmp).inv
  have h := congrArg (fun z ↦ P.sheaf.obj.map z.op) (α.naturality b).symm
  simp only [op_comp, Functor.map_comp] at h
  exact congrArg (fun r ↦ r p) h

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

/-- The comparison of origins is equivariant for the change of slice. -/
theorem mapOrigin_smul (T : Over V.left) (g : (G₂).obj.obj (op T))
    (p : (P₂).sheaf.obj.obj (op T)) :
    mapOrigin a P T (g • p) =
      (show (G₁).obj.obj (op ((D).obj T)) from (G.over U).obj.map ((cmp).inv.app T).op g) •
        mapOrigin a P T p :=
  P.map_smul ((cmp).inv.app T).op g p

/-- Pull a unit of a given weight back to the torsor on the new base. -/
def pullUnit (t : (χ₁).EquivariantUnit m P₁) : (χ₂).EquivariantUnit m P₂ where
  app T p := t.app ((D).obj T) (mapOrigin a P T p)
  naturality b p := by
    rw [mapOrigin_map, t.naturality]
    rfl
  smul T g p := by rw [mapOrigin_smul, t.smul, eval_mapOrigin]

/-- Pullback evaluates on the same test scheme at the corresponding origin. -/
@[simp] theorem pullUnit_app (t : (χ₁).EquivariantUnit m P₁) (T : Over V.left)
    (p : (P₂).sheaf.obj.obj (op T)) :
    (χ.pullUnit a P m t).app T p = t.app ((D).obj T) (mapOrigin a P T p) := by rfl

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

private theorem frame_comparison (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    (b₂ m P₂ T p).hom ≫ (pullback T.hom).map (weightPullbackIso χ hJ hZ a P m).hom =
      compareFrame a.left T.hom (b₁ m P₁ ((D).obj T) (mapOrigin a P T p)).hom := by
  have h := characterFrame_comp_isoOfFrames hZ ((χ₂).character hJ m) P₂
    (pulledFrame χ hJ hZ a P m) (fun b p ↦ pulledFrame_map χ hJ hZ a P m b p)
    (pulledFrame_smul χ hJ hZ a P m) T p
  rw [pulledFrame, Equiv.apply_symm_apply] at h
  exact congrArg Iso.hom h

/-- In corresponding origins the comparison is just the canonical identification
of the two pullbacks, with the unit comparisons on the source. -/
@[reassoc]
theorem frame_weightPullbackIso (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)) :
    (b₂ m P₂ T p).hom ≫ (pullback T.hom).map (weightPullbackIso χ hJ hZ a P m).hom =
      (η (pullback T.hom) ≫ ε (pullback (T.hom ≫ a.left))) ≫
        (b₁ m P₁ ((D).obj T) (mapOrigin a P T p)).hom ≫
          (pullbackComp T.hom a.left).inv.app (L m P₁) :=
  frame_comparison χ hJ hZ a P m T p

local notation "W₁" => WeightEvaluation.weightFunctor χ₁ hJ hZ P₁
local notation "W₂" => WeightEvaluation.weightFunctor χ₂ hJ hZ P₂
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
  rw [← Category.assoc, frame_mul, frame_comparison, ← Category.assoc,
    ← frameTensor_comp_pullback_map, frame_comparison, frame_comparison]
  exact (compareFrame_mul χ hJ hZ a P m n T p).symm

instance : NatTrans.IsMonoidal (weightPullback χ hJ hZ a P).hom where
  unit := by
    refine Hom.ext_of_coversTop hJ _ _ (P₂).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
    erw [weightPullback_hom_app, comp_ε, weightFunctor_ε, weightFunctor_ε,
      Functor.map_comp, Functor.map_comp, (χ₂).frame_one hJ hZ P₂ T p, frame_comparison,
      ← (χ₁).frame_one hJ hZ P₁ ((D).obj T) (mapOrigin a P T p), ← compareFrame_id,
      ← compareFrame_comp, Category.id_comp]
    rfl
  tensor n l := comparison_mul χ hJ hZ a P n.as l.as

-- With commutative weights the lax monoidal structure is inferred via the
-- braiding. Resolve the diamond here, before specializing to a dual lattice:
-- otherwise checking the instance unfolds the entire diagonalizable group.
instance (priority := 1100) {W : Type*} [CommMonoid W] (ψ : WeightEvaluation G W) :
    NatTrans.IsMonoidal (ψ.weightPullback hJ hZ a P).hom := by infer_instance

/-- A comparison of weight lines preserves the section evaluating to one
whenever the evaluation coordinates agree at corresponding origins. -/
theorem evaluation_inv_weightPullbackIso
    (e : L m P₁ ≅ 𝟙_ U.left.Modules) (e' : L' m P₂ ≅ 𝟙_ V.left.Modules)
    (h : ∀ (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)),
      (((χ₂).evaluationEquiv hJ hZ m P₂).symm e').app T p =
      (((χ₁).evaluationEquiv hJ hZ m P₁).symm e).app ((D).obj T) (mapOrigin a P T p)) :
    e'.inv ≫ (c m).hom = ε F ≫ (F).map e.inv := by
  have he : (c m).hom ≫ (F).map e.hom = e'.hom ≫ ε F := by
    refine characterLine_hom_ext hZ ((χ₂).character hJ m) P₂ _ _ fun T p ↦ ?_
    have h₁ := (χ₁).frame_evaluationEquiv hJ hZ m P₁
      (((χ₁).evaluationEquiv hJ hZ m P₁).symm e) ((D).obj T) (mapOrigin a P T p)
    have h₂ := (χ₂).frame_evaluationEquiv hJ hZ m P₂
      (((χ₂).evaluationEquiv hJ hZ m P₂).symm e') T p
    rw [Equiv.apply_symm_apply] at h₁ h₂
    erw [Functor.map_comp, Functor.map_comp, ← Category.assoc, frame_comparison,
      ← compareFrame_comp, h₁, ← h T p, ← Category.assoc, h₂]
    erw [← Category.comp_id (globalSectionsSmul _ _), compareFrame_smul, compareFrame_id]
  apply (cancel_mono ((F).map e.hom)).mp
  rw [Category.assoc, he, Iso.inv_hom_id_assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Evaluation commutes with pullback, using the canonical comparison of tensor units. -/
theorem evaluationEquiv_pullUnit (t : (χ₁).EquivariantUnit m P₁) :
    (χ₂).evaluationEquiv hJ hZ m P₂ (χ.pullUnit a P m t) =
      (c m) ≪≫ (F).mapIso ((χ₁).evaluationEquiv hJ hZ m P₁ t) ≪≫ pullbackObjUnitIso a.left := by
  apply Iso.ext_inv
  apply (cancel_mono (c m).hom).mp
  rw [Iso.trans_inv, Iso.trans_inv,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapIso_inv, ← pullback_ε]
  apply evaluation_inv_weightPullbackIso
  intro T p
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, pullUnit_app]

/-- Pullback of a trivialization can be checked on the values at local origins. -/
theorem evaluation_weightPullbackIso_iff
    (e : L m P₁ ≅ 𝟙_ U.left.Modules) (e' : L' m P₂ ≅ 𝟙_ V.left.Modules) :
    (c m).hom ≫ (F).map e.hom = e'.hom ≫ ε F ↔
      ∀ (T : Over V.left) (p : (P₂).sheaf.obj.obj (op T)),
        (((χ₂).evaluationEquiv hJ hZ m P₂).symm e').app T p =
        (((χ₁).evaluationEquiv hJ hZ m P₁).symm e).app ((D).obj T) (mapOrigin a P T p) := by
  obtain ⟨t, rfl⟩ := ((χ₁).evaluationEquiv hJ hZ m P₁).surjective e
  obtain ⟨s, rfl⟩ := ((χ₂).evaluationEquiv hJ hZ m P₂).surjective e'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have he : ((χ₂).evaluationEquiv hJ hZ m P₂ (χ.pullUnit a P m t)).hom ≫ ε F =
      (c m).hom ≫ (F).map ((χ₁).evaluationEquiv hJ hZ m P₁ t).hom := by
    rw [evaluationEquiv_pullUnit, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Category.assoc, pullback_ε, Iso.hom_inv_id, Category.comp_id]
  rw [← he, cancel_mono]
  constructor
  · intro h T p
    have H := ((χ₂).evaluationEquiv hJ hZ m P₂).injective (Iso.ext h)
    rw [← H, pullUnit_app]
  · intro h
    rw [show s = χ.pullUnit a P m t from EquivariantUnit.ext (funext fun T ↦ funext (h T))]

section Naturality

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

/-- Pulling a unit back and precomposing with a torsor map commute. -/
theorem pullUnit_comp (t : (χ₁).EquivariantUnit m
    (Q.restrict (J.over U.left) U.iteratedSliceBackward)) :
    χ.pullUnit a P m (t.comp f₁) = (χ.pullUnit a Q m t).comp f₂ := by
  apply EquivariantUnit.ext
  funext T p
  rw [pullUnit_app, EquivariantUnit.comp_app, EquivariantUnit.comp_app, pullUnit_app,
    mapOrigin_naturality]

/-- The pullback comparison is natural in morphisms of torsors. -/
@[reassoc]
theorem weightPullbackIso_naturality :
    (((χ₂).transport hJ hZ).map f₂).app (.mk m) ≫ (weightPullbackIso χ hJ hZ a Q m).hom =
      (c m).hom ≫ (F).map ((((χ₁).transport hJ hZ).map f₁).app (.mk m)) := by
  refine characterLine_hom_ext hZ ((χ₂).character hJ m) P₂ _ _ fun T p ↦ ?_
  erw [Functor.map_comp, Functor.map_comp, ← Category.assoc, frame_transport_mk,
    frame_comparison, ← Category.assoc, frame_comparison, ← compareFrame_comp,
    frame_transport_mk, mapOrigin_naturality]
  rfl

end Naturality

/-- Descent of a unit of neutral weight commutes with arbitrary base change. -/
theorem invariantUnit_pullUnit (t : (χ₁).EquivariantUnit 1 P₁) :
    (χ₂).invariantUnit hJ hZ P₂ (χ.pullUnit a P 1 t) =
      Units.map a.left.appTop.hom.toMonoidHom ((χ₁).invariantUnit hJ hZ P₁ t) := by
  refine units_ext_of_coversTop hJ (P₂).coversTop fun ⟨T, ⟨p⟩⟩ ↦ ?_
  rw [(χ₂).invariantUnit_spec hJ hZ P₂ _ T p, pullUnit_app]
  exact ((χ₁).invariantUnit_spec hJ hZ P₁ t ((D).obj T) (mapOrigin a P T p)).symm

end AlgebraicGeometry.Scheme.Modules.WeightEvaluation
