/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Arrow
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import QPainleve.CategoryTheory.Arrow
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Surface pairs with a closed boundary

The surface map determines a pair isomorphism by monicity of the boundary immersion.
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

open IsClosedImmersion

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
    N.boundaryIdeal.comap (surfaceIso e).hom = M.boundaryIdeal :=
  comap_ker_arrowIso e

instance (e : M.pair ≅ N.pair) : (boundaryIso e).hom.IsOver S :=
  ⟨Over.w e.hom.left⟩

variable (P : SurfacePair k)

/-- The specified closed boundary identifies with the subscheme cut out by its ideal. -/
def boundaryImageIso : P.boundary ≅ P.boundaryIdeal.subscheme :=
  (Arrow.leftFunc ⋙ Over.forget S).mapIso (imageArrowIso P.pair)

/-- The boundary comparison is the canonical factorization through the image. -/
theorem boundaryImageIso_hom : P.boundaryImageIso.hom = P.pair.hom.left.toImage :=
  imageArrowIso_hom_left_left P.pair

@[reassoc (attr := simp)]
theorem boundaryImageIso_hom_comp :
    P.boundaryImageIso.hom ≫ P.boundaryIdeal.subschemeι = P.pair.hom.left := by
  rw [boundaryImageIso_hom]
  exact P.pair.hom.left.toImage_imageι

instance :
    P.boundaryImageIso.hom.IsOver (Spec (.of k)) :=
  ⟨Over.w (imageArrowIso P.pair).hom.left⟩

variable {P} {Q : SurfacePair k}

/-- A surface pair isomorphism induces an isomorphism of the subschemes cut out by the
boundary ideals. -/
def imagePairIso (e : P.pair ≅ Q.pair) : P.boundaryIdeal.subscheme ≅ Q.boundaryIdeal.subscheme :=
  (Arrow.leftFunc ⋙ Over.forget S).mapIso (mapImageArrowIso e)

instance (e : P.pair ≅ Q.pair) : (imagePairIso e).hom.IsOver S :=
  ⟨Over.w (mapImageArrowIso e).hom.left⟩

/-- The induced isomorphism commutes with the inclusions into the ambient surfaces. -/
@[reassoc]
theorem imagePairIso_hom_comp (e : P.pair ≅ Q.pair) :
    (imagePairIso e).hom ≫ Q.boundaryIdeal.subschemeι
      = P.boundaryIdeal.subschemeι ≫ (surfaceIso e).hom := by
  have h := congrArg Over.Hom.left (Arrow.w (mapImageArrowIso e).hom)
  rw [mapImageArrowIso_hom_right] at h
  exact h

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
  have h := congrArg (Arrow.leftFunc ⋙ Over.forget S).mapIso
    (imageArrowIso_trans_mapImageArrowIso e)
  rw [Functor.mapIso_trans, Functor.mapIso_trans] at h
  exact h

@[simp]
theorem imagePairIso_refl :
    imagePairIso (P := M) (Q := M) (Iso.refl M.pair) = Iso.refl M.boundaryIdeal.subscheme := by
  simp [imagePairIso]
  rfl

@[simp]
theorem imagePairIso_symm (e : M.pair ≅ N.pair) :
    imagePairIso e.symm = (imagePairIso e).symm := by
  simp [imagePairIso]
  rfl

@[simp]
theorem imagePairIso_trans (e : M.pair ≅ N.pair) (f : N.pair ≅ O.pair) :
    imagePairIso (e ≪≫ f) = imagePairIso e ≪≫ imagePairIso f := by
  simp [imagePairIso]
  rfl

/-- An isomorphism between the two image immersions lifts uniquely to the given
closed boundaries with the same maps on the surfaces and image subschemes. -/
theorem existsUnique_pairIso_of_image (M N : SurfacePair k)
    (e : Arrow.mk (M.boundaryIdeal.subschemeι.asOver S) ≅
      Arrow.mk (N.boundaryIdeal.subschemeι.asOver S)) :
    ∃! f : M.pair ≅ N.pair, (surfaceIso f).hom = e.hom.right.left ∧
      imagePairIso f = (Arrow.leftFunc ⋙ Over.forget S).mapIso e := by
  obtain ⟨f, ⟨hf, hi⟩, _⟩ := existsUnique_arrowIso_of_image M.pair N.pair e
  refine ⟨f, ⟨congrArg Over.Hom.left hf, ?_⟩,
    fun _ h ↦ Iso.ext (Arrow.right_left_injective (h.1.trans (congrArg Over.Hom.left hf).symm))⟩
  rw [imagePairIso, hi]

open Scheme Scheme.IdealSheafData

variable (P) [PrestableFamily (P.boundary ↘ Spec (.of k))]

/-- The subscheme cut out by the ideal of a prestable boundary is prestable. -/
instance prestable_boundaryImage : PrestableFamily (P.boundaryIdeal.subscheme ↘ Spec (.of k)) := by
  exact (image_over_iff P.pair (@PrestableFamily)).mpr
    (inferInstanceAs (PrestableFamily (P.boundary ↘ S)))

/-- The subscheme of a prestable boundary is at worst nodal over the ground field. -/
theorem boundaryIdeal_nodal :
    AtWorstNodalOfRelativeDimensionOne (P.boundaryIdeal.subschemeι ≫ (P.surface ↘ S)) := by
  rw [← over_eq_subschemeι_comp]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

end SurfacePair

end QPainleve
