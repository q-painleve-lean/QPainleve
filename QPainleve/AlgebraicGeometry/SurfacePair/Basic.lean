/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.SurfaceIntersection
public import QPainleve.AlgebraicGeometry.Curves.Node.CycleAction
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Marked surfaces with numbered nodal boundary

The boundary immersion, its numbering and the Picard marking give successive
structures. The surface map determines a pair isomorphism by monicity of
the boundary immersion.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace QPainleve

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
instance : IsNormalScheme M.surface :=
  (M.surface ↘ S).isNormalScheme_of_smoothOfRelativeDimension_two

variable {M} {N O : SurfacePair k}

/-- The surface isomorphism underlying an isomorphism of surface pairs. -/
def surfaceIso (e : M.pair ≅ N.pair) : M.surface ≅ N.surface :=
  (Arrow.rightFunc ⋙ Over.forget S).mapIso e

/-- A pair isomorphism is determined by the map of ambient surfaces. -/
theorem surfaceIso_injective : Function.Injective (surfaceIso (M := M) (N := N)) := by
  intro e f h
  have hr : e.hom.right = f.hom.right :=
    Over.OverMorphism.ext (congrArg Iso.hom h)
  apply Iso.ext
  refine Arrow.hom_ext _ _ (Over.OverMorphism.ext ?_) hr
  apply (cancel_mono N.pair.hom.left).mp
  exact congrArg Over.Hom.left ((Arrow.w e.hom).trans
    ((congrArg (M.pair.hom ≫ ·) hr).trans (Arrow.w f.hom).symm))

variable (M N) in
/-- A surface isomorphism over the ground field that pulls back the target boundary ideal to
the source boundary ideal lifts to a unique isomorphism of pairs. -/
theorem existsUnique_pairIso_of_boundaryIdeal (g : M.surface ≅ N.surface)
    (hover : g.hom ≫ (N.surface ↘ S) = M.surface ↘ S)
    (hker : N.boundaryIdeal.comap g.hom = M.boundaryIdeal) :
    ∃! e : M.pair ≅ N.pair, (surfaceIso e).hom = g.hom := by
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
  exact ⟨e, rfl, fun _ h ↦ surfaceIso_injective (Iso.ext h)⟩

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

/-- Passing to the image boundary commutes with the original boundary map. -/
theorem boundaryImageIso_trans_imagePairIso (e : M.pair ≅ N.pair) :
    M.boundaryImageIso ≪≫ imagePairIso e = boundaryIso e ≪≫ N.boundaryImageIso := by
  simp [imagePairIso]

@[simp]
theorem imagePairIso_refl :
    imagePairIso (P := M) (Q := M) (Iso.refl M.pair) = Iso.refl M.boundaryIdeal.subscheme := by
  simp [imagePairIso]

@[simp]
theorem imagePairIso_symm (e : M.pair ≅ N.pair) :
    imagePairIso e.symm = (imagePairIso e).symm := by
  ext1
  simp [imagePairIso]

@[simp]
theorem imagePairIso_trans (e : M.pair ≅ N.pair) (f : N.pair ≅ O.pair) :
    imagePairIso (e ≪≫ f) = imagePairIso e ≪≫ imagePairIso f := by
  ext1
  simp [imagePairIso]

/-- An isomorphism between the two image immersions lifts uniquely to the given
closed boundaries with the same maps on the surfaces and image subschemes. -/
theorem existsUnique_pairIso_of_image (M N : SurfacePair k)
    (e : Arrow.mk (M.boundaryIdeal.subschemeι.asOver S) ≅
      Arrow.mk (N.boundaryIdeal.subschemeι.asOver S)) :
    ∃! f : M.pair ≅ N.pair, (surfaceIso f).hom = e.hom.right.left ∧
      imagePairIso f = (Arrow.leftFunc ⋙ Over.forget S).mapIso e := by
  let i (P : SurfacePair k) : P.pair ≅ Arrow.mk (P.boundaryIdeal.subschemeι.asOver S) :=
    Arrow.isoMk (Over.isoMk P.boundaryImageIso (by
      change P.boundaryImageIso.hom ≫ (P.boundaryIdeal.subscheme ↘ S) = P.boundary ↘ S
      exact HomIsOver.comp_over)) (Iso.refl _) (by
      ext1
      exact P.boundaryImageIso_hom_comp.trans (Category.comp_id _).symm)
  let f := i M ≪≫ e ≪≫ (i N).symm
  have hf : (surfaceIso f).hom = e.hom.right.left := by
    change 𝟙 M.surface ≫ e.hom.right.left ≫ 𝟙 N.surface = _
    rw [Category.id_comp]
    exact Category.comp_id _
  refine ⟨f, ⟨hf, Iso.ext ((cancel_mono N.boundaryIdeal.subschemeι).mp ?_)⟩,
    fun _ h ↦ surfaceIso_injective (Iso.ext (h.1.trans hf.symm))⟩
  rw [imagePairIso_hom_comp, hf]
  exact (congrArg Over.Hom.left (Arrow.w e.hom)).symm

end SurfacePair

open SurfacePair

variable [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type u} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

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

end QPainleve
