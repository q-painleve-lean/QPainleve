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

import QPainleve.AlgebraicGeometry.IdealSheaf.Arrow
import QPainleve.CategoryTheory.Arrow
import QPainleve.LinearAlgebra.BilinearForm.Isometry

/-!
# Marked surfaces with numbered nodal boundary

The boundary immersion, its numbering and the Picard marking give successive
structures. The surface map determines a pair isomorphism by monicity of
the boundary immersion.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u v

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

instance : M.surface.IsSeparated := Scheme.IsSeparated.of_isSeparated (M.surface ↘ S)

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

/-- The ambient map is the right component of the underlying arrow morphism. -/
theorem surfaceIso_hom (e : M.pair ≅ N.pair) : (surfaceIso e).hom = e.hom.right.left := (rfl)

/-- A pair isomorphism is determined by the map of ambient surfaces. -/
theorem surfaceIso_injective : Function.Injective (surfaceIso (M := M) (N := N)) := by
  intro e f h
  exact Iso.ext (Arrow.right_left_injective (congrArg Iso.hom h))

variable (M N) in
/-- A surface isomorphism over the ground field that pulls back the target boundary ideal to
the source boundary ideal lifts to a unique isomorphism of pairs. -/
theorem existsUnique_pairIso_of_boundaryIdeal (g : M.surface ≅ N.surface)
    (hover : g.hom ≫ (N.surface ↘ S) = M.surface ↘ S)
    (hker : N.boundaryIdeal.comap g.hom = M.boundaryIdeal) :
    ∃! e : M.pair ≅ N.pair, (surfaceIso e).hom = g.hom := by
  exact IsClosedImmersion.existsUnique_arrowIso_of_comap_ker M.pair N.pair g hover hker

/-- The boundary isomorphism underlying an isomorphism of surface pairs. -/
def boundaryIso (e : M.pair ≅ N.pair) : M.boundary ≅ N.boundary :=
  (Arrow.leftFunc ⋙ Over.forget S).mapIso e

/-- The boundary map is the left component of the underlying arrow morphism. -/
theorem boundaryIso_hom (e : M.pair ≅ N.pair) : (boundaryIso e).hom = e.hom.left.left := (rfl)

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

@[reassoc (attr := simp)]
theorem boundaryImageIso_hom_comp :
    P.boundaryImageIso.hom ≫ P.boundaryIdeal.subschemeι = P.pair.hom.left :=
  P.pair.hom.left.toImage_imageι

instance :
    P.boundaryImageIso.hom.IsOver (Spec (.of k)) :=
  inferInstanceAs (P.pair.hom.left.toImage.IsOver (Spec (.of k)))

variable {P} {Q : SurfacePair k}

/-- A surface pair isomorphism induces an isomorphism of the subschemes cut out by the
boundary ideals. -/
def imagePairIso (e : P.pair ≅ Q.pair) : P.boundaryIdeal.subscheme ≅ Q.boundaryIdeal.subscheme :=
  P.boundaryImageIso.symm ≪≫ (boundaryIso e ≪≫ Q.boundaryImageIso)

instance (e : P.pair ≅ Q.pair) : (imagePairIso e).hom.IsOver S :=
  inferInstanceAs ((P.boundaryImageIso.inv ≫ (boundaryIso e).hom ≫
    Q.boundaryImageIso.hom).IsOver S)

/-- The induced isomorphism commutes with the inclusions into the ambient surfaces. -/
@[reassoc]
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
  obtain ⟨f, hf, hu⟩ := IsClosedImmersion.existsUnique_arrowIso_of_image M.pair N.pair e
  refine ⟨f, ⟨hf, Iso.ext ((cancel_mono N.boundaryIdeal.subschemeι).mp ?_)⟩,
    fun _ h ↦ hu _ h.1⟩
  rw [imagePairIso_hom_comp, surfaceIso_hom, hf]
  exact (congrArg Over.Hom.left (Arrow.w e.hom)).symm

open Scheme Scheme.IdealSheafData

variable (P) [PrestableFamily (P.boundary ↘ Spec (.of k))]

/-- The subscheme cut out by the ideal of a prestable boundary is prestable. -/
instance prestable_boundaryImage : PrestableFamily (P.boundaryIdeal.subscheme ↘ Spec (.of k)) := by
  have h : P.boundaryImageIso.hom ≫ (P.boundaryIdeal.subscheme ↘ Spec (.of k)) =
      (P.boundary ↘ Spec (.of k)) := HomIsOver.comp_over
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily)
    P.boundaryImageIso.hom _).mp (by rw [h]; infer_instance)

/-- The subscheme of a prestable boundary is at worst nodal over the ground field. -/
theorem boundaryIdeal_nodal :
    AtWorstNodalOfRelativeDimensionOne (P.boundaryIdeal.subschemeι ≫ (P.surface ↘ S)) := by
  rw [← over_eq_subschemeι_comp]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

end SurfacePair

open SurfacePair

variable [IsSepClosed k] (n : ℕ) [NeZero n]
  {L : Type v} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

/-- A surface pair whose nodal boundary has numbered components and branches. -/
structure NumberedSurfacePair extends SurfacePair k where
  /-- The boundary is a prestable curve. -/
  [prestable : PrestableFamily (toSurfacePair.boundary ↘ S)]
  /-- Numbered components, nodes, and branch orders of the unmarked boundary. -/
  cycle : Scheme.NodalCycleNumbering (k := k) (X := toSurfacePair.boundary)
    (Empty.elim : Empty → (toSurfacePair.boundary ↘ S).smoothLocus) n

namespace NumberedSurfacePair

attribute [instance] prestable

open Scheme

variable {k n} (P : NumberedSurfacePair k n)

/-- The cycle numbering transported to the subscheme cut out by the boundary ideal. -/
def imageCycle :
    NodalCycleNumbering (Empty.elim : Empty → (P.boundaryIdeal.subscheme ↘ S).smoothLocus) n :=
  P.boundaryImageIso.mapNodalCycleNumbering P.cycle

/-- Compute the transported numbering using the canonical isomorphism onto the image. -/
theorem imageCycle_def : P.imageCycle =
    P.boundaryImageIso.mapNodalCycleNumbering P.cycle := (rfl)

/-- Transport to the boundary subscheme preserves the numbered branches. -/
@[simp]
theorem boundaryCycleAction_boundaryImageIso :
    P.boundaryImageIso.boundaryCycleAction P.cycle (imageCycle P) = 1 := by
  exact P.boundaryImageIso.boundaryCycleAction_mapNodalCycleNumbering P.cycle

variable {P} {Q : NumberedSurfacePair k n}

/-- Transport to the image subschemes preserves the entire action on the numbered branches. -/
@[simp]
theorem imagePairIso_boundaryAction (e : P.pair ≅ Q.pair) :
    (imagePairIso e).boundaryCycleAction P.imageCycle Q.imageCycle =
      (boundaryIso e).boundaryCycleAction P.cycle Q.cycle := by
  let : (P.boundaryImageIso ≪≫ imagePairIso e).hom.IsOver S :=
    inferInstanceAs ((P.boundaryImageIso.hom ≫ (imagePairIso e).hom).IsOver S)
  let : (boundaryIso e ≪≫ Q.boundaryImageIso).hom.IsOver S :=
    inferInstanceAs (((boundaryIso e).hom ≫ Q.boundaryImageIso.hom).IsOver S)
  have h := (P.boundaryImageIso ≪≫ imagePairIso e).boundaryCycleAction_congr
    P.cycle Q.imageCycle _ (boundaryImageIso_trans_imagePairIso e)
  rwa [Iso.boundaryCycleAction_trans _ _ P.imageCycle,
    Iso.boundaryCycleAction_trans (boundaryIso e) _ Q.cycle,
    boundaryCycleAction_boundaryImageIso, boundaryCycleAction_boundaryImageIso, one_mul,
    mul_one] at h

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
@[simp high]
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
    (Chow.intersectionBilinForm k M.surface).IsPerfPair :=
  M.marking.isPerfPair_iff.mp inferInstance

end MarkedPair

end QPainleve
