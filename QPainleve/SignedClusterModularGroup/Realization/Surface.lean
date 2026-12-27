/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Curves.Node.CycleAction
public import QPainleve.Geometry.Toric.CharacterTorus.Scheme
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Marked surfaces with numbered nodal boundary

The closed immersion, boundary numbering, Picard isometry and evaluation live in
successive structures. Changing the target of an evaluation preserves the entire
marked pair definitionally. In particular its Picard group and numbered branches
can be used without a change of coordinates.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace QPainleve.SignedClusterModularGroup

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- A smooth projective integral surface with a closed boundary over the ground field. -/
structure SurfacePair where
  /-- The boundary immersion in schemes over the ground field. -/
  pair : Arrow (Over S)
  /-- The boundary is a closed subscheme. -/
  [closedImmersion : IsClosedImmersion pair.hom.left]
  /-- The surface is integral. -/
  [integral : IsIntegral pair.right.left]
  /-- The surface is smooth of relative dimension two. -/
  [smooth : SmoothOfRelativeDimension 2 pair.right.hom]
  /-- The surface is projective. -/
  [projective : @Scheme.IsProjectiveOver k _ pair.right.left ⟨pair.right.hom⟩]

namespace SurfacePair

variable {k} (M : SurfacePair k)

/-- The ambient surface of the pair. -/
abbrev surface : Scheme := M.pair.right.left

/-- The closed boundary of the pair. -/
abbrev boundary : Scheme := M.pair.left.left

/-- The ideal cutting out the closed boundary in the surface. -/
abbrev boundaryIdeal : M.surface.IdealSheafData := M.pair.hom.left.ker

attribute [instance] integral closedImmersion projective

instance : SmoothOfRelativeDimension 2 (M.surface ↘ S) := M.smooth

instance : M.surface.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from (M.surface ↘ S)]
  infer_instance

instance : IsNoetherian M.surface := isNoetherian_of_finiteType (M.surface ↘ S)

instance (p : M.surface) : UniqueFactorizationMonoid (M.surface.presheaf.stalk p) :=
  (M.surface ↘ S).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two p

/-- The ambient surface is normal by smoothness over the field. -/
instance : IsNormalScheme M.surface := by
  let : Smooth (M.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsRegular M.surface := IsRegular.of_smooth (M.surface ↘ S)
  exact IsRegular.isNormal

variable {M} {N O : SurfacePair k}

/-- The surface isomorphism underlying an isomorphism of surface pairs. -/
def surfaceIso (e : M.pair ≅ N.pair) : M.surface ≅ N.surface :=
  (Arrow.rightFunc ⋙ Over.forget S).mapIso e

variable (M N) in
/-- A surface isomorphism over the ground field that pulls back the target boundary ideal to
the source boundary ideal lifts to an isomorphism of pairs. -/
theorem exists_pairIso_of_boundaryIdeal (g : M.surface ≅ N.surface)
    (hover : g.hom ≫ (N.surface ↘ S) = M.surface ↘ S)
    (hker : N.boundaryIdeal.comap g.hom = M.boundaryIdeal) :
    ∃ e : M.pair ≅ N.pair, (surfaceIso e).hom = g.hom := by
  obtain ⟨d, hd⟩ := N.pair.hom.left.ker.exists_iso_of_comap_eq_ker g M.pair.hom.left hker
  let d' := d ≪≫ (asIso N.pair.hom.left.toImage).symm
  have hi : N.pair.hom.left.toImage ≫ N.pair.hom.left.ker.subschemeι = N.pair.hom.left :=
    N.pair.hom.left.toImage_imageι
  have hd' : d'.hom ≫ N.pair.hom.left = M.pair.hom.left ≫ g.hom := by
    simpa only [d', Iso.trans_hom, Iso.symm_hom, ← hi, Category.assoc, asIso_inv,
      IsIso.inv_hom_id_assoc] using hd
  have hdOver : d'.hom ≫ N.pair.left.hom = M.pair.left.hom := by
    have hover' : g.hom ≫ N.pair.right.hom = M.pair.right.hom := hover
    rw [← Over.w N.pair.hom, ← Category.assoc, hd', Category.assoc, hover', Over.w M.pair.hom]
  let e := Arrow.isoMk (Over.isoMk d' hdOver) (Over.isoMk g hover) (by ext1; exact hd')
  exact ⟨e, rfl⟩

/-- The boundary isomorphism underlying an isomorphism of surface pairs. -/
def boundaryIso (e : M.pair ≅ N.pair) : M.boundary ≅ N.boundary :=
  (Arrow.leftFunc ⋙ Over.forget S).mapIso e

instance (e : M.pair ≅ N.pair) : (surfaceIso e).hom.IsOver S :=
  ⟨Over.w e.hom.right⟩

/-- An isomorphism of surface pairs intertwines the two boundary immersions. -/
@[reassoc]
theorem boundaryIso_hom_comp (e : M.pair ≅ N.pair) :
    (boundaryIso e).hom ≫ N.pair.hom.left = M.pair.hom.left ≫ (surfaceIso e).hom :=
  congrArg (fun f ↦ f.left) (Arrow.w e.hom)

/-- A surface pair isomorphism pulls the ideal of the target boundary back to
the ideal of the source boundary. -/
@[simp]
theorem comap_boundaryIdeal_surfaceIso (e : M.pair ≅ N.pair) :
    N.boundaryIdeal.comap (surfaceIso e).hom = M.boundaryIdeal := by
  rw [boundaryIdeal, boundaryIdeal,
    ← Scheme.Hom.comap_ker_comp_of_isClosedImmersion M.pair.hom.left (surfaceIso e).hom,
    ← boundaryIso_hom_comp, Scheme.Hom.ker_comp_of_isIso]

instance (e : M.pair ≅ N.pair) : (boundaryIso e).hom.IsOver S :=
  ⟨Over.w e.hom.left⟩

variable (P : SurfacePair k)

/-- The specified closed boundary identifies with the subscheme cut out by its ideal. -/
def boundaryImageIso : P.boundary ≅ P.boundaryIdeal.subscheme :=
  asIso P.pair.hom.left.toImage

@[reassoc]
theorem boundaryImageIso_hom_comp :
    P.boundaryImageIso.hom ≫ P.boundaryIdeal.subschemeι = P.pair.hom.left :=
  P.pair.hom.left.toImage_imageι

instance :
    P.boundaryImageIso.hom.IsOver (Spec (.of k)) := by
  constructor
  rw [Scheme.IdealSheafData.over_eq_subschemeι_comp, boundaryImageIso_hom_comp_assoc]
  exact Over.w P.pair.hom

variable {P} {Q : SurfacePair k}

/-- A surface pair isomorphism induces an isomorphism of the subschemes cut out by the
boundary ideals. -/
@[expose]
def imagePairIso (e : P.pair ≅ Q.pair) : P.boundaryIdeal.subscheme ≅ Q.boundaryIdeal.subscheme :=
  P.boundaryImageIso.symm ≪≫ (boundaryIso e ≪≫ Q.boundaryImageIso)

instance (e : P.pair ≅ Q.pair) : (imagePairIso e).hom.IsOver S :=
  inferInstanceAs ((P.boundaryImageIso.inv ≫ (boundaryIso e).hom ≫
    Q.boundaryImageIso.hom).IsOver S)

/-- The induced isomorphism commutes with the inclusions into the ambient surfaces. -/
theorem imagePairIso_hom_comp (e : P.pair ≅ Q.pair) :
    (imagePairIso e).hom ≫ Q.boundaryIdeal.subschemeι
      = P.boundaryIdeal.subschemeι ≫ (surfaceIso e).hom := by
  apply (cancel_epi P.boundaryImageIso.hom).mp
  simpa only [imagePairIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc,
    boundaryImageIso_hom_comp_assoc, boundaryImageIso_hom_comp] using
      boundaryIso_hom_comp e

@[simp]
theorem surfaceIso_refl : surfaceIso (M := M) (N := M) (Iso.refl M.pair) =
    Iso.refl M.surface :=
  Functor.mapIso_refl _ _

@[simp]
theorem boundaryIso_refl : boundaryIso (M := M) (N := M) (Iso.refl M.pair) =
    Iso.refl M.boundary :=
  Functor.mapIso_refl _ _

@[simp]
theorem surfaceIso_symm (e : M.pair ≅ N.pair) :
    surfaceIso (M := N) (N := M) e.symm = (surfaceIso e).symm :=
  Functor.mapIso_symm (Arrow.rightFunc ⋙ Over.forget S) e

@[simp]
theorem boundaryIso_symm (e : M.pair ≅ N.pair) :
    boundaryIso (M := N) (N := M) e.symm = (boundaryIso e).symm :=
  Functor.mapIso_symm (Arrow.leftFunc ⋙ Over.forget S) e

@[simp]
theorem surfaceIso_trans (e : M.pair ≅ N.pair) (f : N.pair ≅ O.pair) :
    surfaceIso (M := M) (N := O) (e ≪≫ f) = surfaceIso e ≪≫ surfaceIso f :=
  Functor.mapIso_trans _ _ _

@[simp]
theorem boundaryIso_trans (e : M.pair ≅ N.pair) (f : N.pair ≅ O.pair) :
    boundaryIso (M := M) (N := O) (e ≪≫ f) = boundaryIso e ≪≫ boundaryIso f :=
  Functor.mapIso_trans _ _ _

end SurfacePair

open SurfacePair

variable [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type u} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) (X : Scheme.{u})

/-- A surface pair whose nodal boundary has numbered components and branches. -/
structure NumberedSurfacePair extends SurfacePair k where
  /-- The boundary is a prestable curve. -/
  [prestable : PrestableFamily (toSurfacePair.boundary ↘ S)]
  /-- Numbered components, nodes, and branch orders of the unmarked boundary. -/
  cycle : Scheme.NodalCycleNumbering (k := k) (X := toSurfacePair.boundary)
    (Empty.elim : Empty → (toSurfacePair.boundary ↘ S).smoothLocus) n

namespace NumberedSurfacePair

variable {k n} (M : NumberedSurfacePair k n)

attribute [instance] prestable

/-- The closed subscheme defined by the boundary ideal is at worst nodal over the ground field. -/
theorem boundaryIdeal_nodal :
    AtWorstNodalOfRelativeDimensionOne
      (M.boundaryIdeal.subschemeι ≫ (M.surface ↘ S)) := by
  have hi : M.pair.hom.left.toImage ≫ M.pair.hom.left.ker.subschemeι = M.pair.hom.left :=
    M.pair.hom.left.toImage_imageι
  have hOver : M.pair.hom.left ≫ (M.surface ↘ S) = M.pair.left.hom := Over.w M.pair.hom
  rw [boundaryIdeal,
    ← MorphismProperty.cancel_left_of_respectsIso (P := @AtWorstNodalOfRelativeDimensionOne)
    M.pair.hom.left.toImage, ← Category.assoc, hi, hOver]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := M.boundary ↘ S)

end NumberedSurfacePair

/-- A numbered pair with a fixed isometry from the integral lattice to its Picard group. -/
structure MarkedPair extends NumberedSurfacePair k n where
  /-- The marking identifies the fixed integral form with the surface intersection pairing. -/
  marking :
    letI : SmoothOfRelativeDimension 2 (toNumberedSurfacePair.surface ↘ S) := smooth
    B.IsometryEquiv (Chow.intersectionBilinForm k toNumberedSurfacePair.surface)

namespace MarkedPair

variable {k n B} (M : MarkedPair k n B)

/-- The underlying Picard marking, with tensor product written additively. -/
def picardMarking : L ≃ₗ[ℤ] Additive (LineBundleClass M.surface) :=
  M.marking.toLinearEquiv

/-- The underlying Picard marking evaluates to the same class as the intersection marking. -/
theorem picardMarking_apply (a : L) :
    M.picardMarking a = M.marking a :=
  (rfl)

/-- The Picard marking sends the fixed form to the intersection form on the surface. -/
theorem intersectionBilinForm_picardMarking (x y : L) :
    Chow.intersectionBilinForm k M.surface (M.picardMarking x) (M.picardMarking y) = B x y :=
  M.marking.map_app y x

/-- The intersection number of two marked classes is their lattice pairing. -/
@[simp]
theorem classIntersectionNumber_picardMarking (x y : L) :
    Chow.classIntersectionNumber k M.surface (M.picardMarking x).toMul
      (M.picardMarking y).toMul = B x y :=
  (Chow.intersectionBilinForm_apply k M.surface _ _).symm.trans
    (M.intersectionBilinForm_picardMarking x y)

include M in
/-- The form of a marked pair is symmetric. -/
theorem isSymm : B.IsSymm :=
  M.marking.isSymm_iff.mp (Chow.isSymm_intersectionBilinForm k M.surface)

/-- A perfect pairing on the marked lattice gives a perfect Picard intersection pairing. -/
theorem isPerfPair_intersectionForm [B.IsPerfPair] :
    (Chow.intersectionBilinForm k M.surface).IsPerfPair := by
  refine LinearMap.IsPerfPair.congr B M.marking.toLinearEquiv.symm
    M.marking.toLinearEquiv.symm _ (LinearMap.ext₂ fun x y ↦ ?_)
  simpa only [LinearMap.compl₁₂_apply, LinearEquiv.symm_symm, LinearEquiv.coe_toLinearMap,
    LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv] using M.marking.map_app y x

/-- The marked lattice of a rational surface over an algebraically closed field has a
perfect pairing. -/
theorem isPerfPair_of_isRationalOver [IsAlgClosed k] [Scheme.IsRationalOver (M.surface ↘ S)] :
    B.IsPerfPair := by
  let := Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k M.surface
  refine LinearMap.IsPerfPair.congr (Chow.intersectionBilinForm k M.surface)
    M.picardMarking M.picardMarking B
    (LinearMap.ext₂ fun x y ↦ ?_)
  change B (M.marking.symm x) (M.marking.symm y) = _
  exact M.marking.symm.map_app y x

end MarkedPair

/-- A marked pair equipped with a rational evaluation into the independent X coordinates. -/
structure MarkedSurface extends MarkedPair k n B where
  /-- The evaluation on the fixed surface. -/
  evaluation : toMarkedPair.surface ⤏ X

namespace MarkedSurface

variable {k n B X} (M : MarkedSurface k n B X)

/-- Equip the same marked pair with a new rational evaluation. -/
@[expose, simps toMarkedPair evaluation]
def withEvaluation {Y : Scheme.{u}} (f : M.surface ⤏ Y) : MarkedSurface k n B Y :=
  ⟨M.toMarkedPair, f⟩

/-- Postcompose the evaluation of a marked surface by a regular morphism. -/
@[expose, simps! toMarkedPair evaluation]
def compEvaluation {Y : Scheme.{u}} (g : X ⟶ Y) : MarkedSurface k n B Y :=
  M.withEvaluation (M.evaluation.compHom g)

/-- Postcomposition by the identity preserves the marked surface. -/
@[simp] theorem compEvaluation_id : M.compEvaluation (𝟙 X) = M := by
  rw [compEvaluation, Scheme.RationalMap.compHom_id]
  rfl

/-- Successive changes of evaluation compose in the target category. -/
@[simp] theorem compEvaluation_compEvaluation {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (M.compEvaluation f).compEvaluation g = M.compEvaluation (f ≫ g) := by
  have h : (M.evaluation.compHom f).compHom g = M.evaluation.compHom (f ≫ g) :=
    Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ (by
      simp only [Scheme.RationalMap.fromFunctionField_compHom, Category.assoc])
  exact congrArg M.withEvaluation h

end MarkedSurface

end QPainleve.SignedClusterModularGroup

namespace QPainleve.SignedClusterModularGroup

variable {k : Type u} [Field k] [IsSepClosed k] {n : ℕ} [NeZero n]
  {L : Type u} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

namespace MarkedSurface

variable {ι : Type u}
  (M : MarkedSurface k n B (QPainleve.CharacterTorus.scheme k (ι →₀ ℤ)))

local notation "invX" => QPainleve.CharacterTorus.map k
  (AddEquiv.toAddMonoidHom (AddEquiv.neg (ι →₀ ℤ)))

/-- Read the same marked pair with the opposite boundary orientation and all
independent X coordinates inverted. The underlying pair is definitionally the
same so its Picard classes and rational maps have the same source. -/
@[expose]
def invert : MarkedSurface k n B (QPainleve.CharacterTorus.scheme k (ι →₀ ℤ)) :=
  { M.compEvaluation invX with cycle := M.cycle.reverse }

@[simp]
theorem invert_pair : M.invert.pair = M.pair := (rfl)

@[simp]
theorem invert_evaluation :
    M.invert.evaluation = M.evaluation.compHom invX := (rfl)

@[simp]
theorem invert_picardMarking (a : L) :
    M.invert.picardMarking a = M.picardMarking a := (rfl)

@[simp]
theorem invert_cycle :
    M.invert.cycle = M.cycle.reverse := (rfl)

end MarkedSurface

end QPainleve.SignedClusterModularGroup
