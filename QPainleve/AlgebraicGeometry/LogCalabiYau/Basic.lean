/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.Support
public import QPainleve.AlgebraicGeometry.Curves.Node.Cartier
public import QPainleve.AlgebraicGeometry.IdealSheaf.Arrow
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Factorial
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LogCalabiYau.Basic
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.CategoryTheory.Arrow

/-!
# Surface pairs and log Calabi–Yau surfaces

A `SurfacePair` bundles a smooth projective integral surface over a field `k` together with an
ideal sheaf `boundaryIdeal` cutting out its closed boundary `boundary := boundaryIdeal.subscheme`.
This aligns directly with Tau Ceti's ideal-sheaf predicate `IsLogCalabiYauPair k 2`, avoiding any
auxiliary boundary-image comparison.

## Main declarations

* `QPainleve.SurfacePair`: a smooth projective integral surface over `k` with a closed boundary
  ideal sheaf.
* `QPainleve.SurfacePair.ofIsLogCalabiYauPair`: packages any two-dimensional
  `IdealSheafData.IsLogCalabiYauPair` from Tau Ceti as a `SurfacePair`.
* `QPainleve.SurfacePair.IsLogCalabiYau`: the log Calabi–Yau condition on a `SurfacePair`.
* `QPainleve.SurfacePair.surfaceIso`, `QPainleve.SurfacePair.boundaryIso`,
  `QPainleve.SurfacePair.existsUnique_pairIso_of_boundaryIdeal`: pair isomorphisms.
* `QPainleve.SurfacePair.boundaryLineBundleClass`: the divisor class `[𝒪_X(D)]` of a prestable
  boundary.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace QPainleve

variable (k : Type u) [Field k]

local notation "S" => Spec (CommRingCat.of k)

/-- A smooth projective integral surface over `k` equipped with a closed boundary ideal sheaf. -/
structure SurfacePair where
  /-- The ambient smooth projective integral surface. -/
  surface : Scheme.{u}
  /-- The structure morphism over `Spec k`. -/
  [over : surface.Over S]
  /-- The ambient surface is integral. -/
  [integral : IsIntegral surface]
  /-- The ambient surface is smooth of relative dimension two over `k`. -/
  [smooth : SmoothOfRelativeDimension 2 (surface ↘ S)]
  /-- The ambient surface is projective over `k`. -/
  [projective : surface.IsProjectiveOver k]
  /-- The ideal sheaf cutting out the closed boundary in `surface`. -/
  boundaryIdeal : surface.IdealSheafData

namespace SurfacePair

open IsClosedImmersion Scheme Scheme.IdealSheafData

variable {k} (M : SurfacePair k)

attribute [instance] over integral smooth projective

/-- The closed boundary subscheme cut out by `M.boundaryIdeal`. -/
abbrev boundary : Scheme.{u} := M.boundaryIdeal.subscheme

/-- The closed immersion of the boundary into the ambient surface. -/
abbrev boundaryι : M.boundary ⟶ M.surface := M.boundaryIdeal.subschemeι

/-- The boundary immersion viewed as an object of `Arrow (Over S)`. -/
abbrev pair : Arrow (Over S) :=
  Arrow.mk (X := Over.mk (M.boundary ↘ S)) (Y := Over.mk (M.surface ↘ S)) (M.boundaryι.asOver S)

instance : IsClosedImmersion M.pair.hom.left :=
  inferInstanceAs (IsClosedImmersion M.boundaryIdeal.subschemeι)

instance : M.surface.IsSeparated := Scheme.IsSeparated.of_isSeparated (M.surface ↘ S)

instance : IsNoetherian M.surface := isNoetherian_of_finiteType (M.surface ↘ S)

instance : Smooth (M.surface ↘ S) := SmoothOfRelativeDimension.smooth 2 (M.surface ↘ S)

instance (p : M.surface) : UniqueFactorizationMonoid (M.surface.presheaf.stalk p) :=
  (M.surface ↘ S).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two p

/-- The ambient surface is normal by smoothness over the field. -/
instance : IsNormalScheme M.surface :=
  (M.surface ↘ S).isNormalScheme_of_smoothOfRelativeDimension_two

@[simp]
theorem pair_hom_left_ker : M.pair.hom.left.ker = M.boundaryIdeal :=
  M.boundaryIdeal.ker_subschemeι

/-- Package a two-dimensional log Calabi–Yau pair in Tau Ceti's sense as a `SurfacePair`. -/
abbrev ofIsLogCalabiYauPair {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] {D : X.IdealSheafData}
    (hD : D.IsLogCalabiYauPair k 2) : SurfacePair k where
  surface := X
  integral := hD.isIntegral
  projective := hD.isProjectiveOver
  boundaryIdeal := D

/-- A surface pair is a log Calabi–Yau surface when its boundary satisfies Tau Ceti's
`IsLogCalabiYauPair k 2` predicate. -/
abbrev IsLogCalabiYau : Prop :=
  M.boundaryIdeal.IsLogCalabiYauPair k 2

@[simp]
theorem ofIsLogCalabiYauPair_surface {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] {D : X.IdealSheafData}
    (hD : D.IsLogCalabiYauPair k 2) :
    (ofIsLogCalabiYauPair hD).surface = X :=
  (rfl)

@[simp]
theorem ofIsLogCalabiYauPair_boundaryIdeal {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] {D : X.IdealSheafData}
    (hD : D.IsLogCalabiYauPair k 2) :
    (ofIsLogCalabiYauPair hD).boundaryIdeal = D :=
  (rfl)

/-- The `SurfacePair` built from a two-dimensional `IsLogCalabiYauPair` satisfies
`SurfacePair.IsLogCalabiYau`. -/
@[simp]
theorem isLogCalabiYau_ofIsLogCalabiYauPair {X : Scheme.{u}} [X.Over S]
    [SmoothOfRelativeDimension 2 (X ↘ S)] {D : X.IdealSheafData}
    (hD : D.IsLogCalabiYauPair k 2) :
    (ofIsLogCalabiYauPair hD).IsLogCalabiYau :=
  hD

variable {M} {N O : SurfacePair k}

/-- The surface isomorphism underlying an isomorphism of surface pairs. -/
def surfaceIso (e : M.pair ≅ N.pair) : M.surface ≅ N.surface :=
  (Arrow.rightFunc ⋙ Over.forget S).mapIso e

/-- The ambient map is the right component of the underlying arrow morphism. -/
theorem surfaceIso_hom (e : M.pair ≅ N.pair) : (surfaceIso e).hom = e.hom.right.left := (rfl)

/-- The inverse ambient map is the right component of the inverse arrow morphism. -/
theorem surfaceIso_inv (e : M.pair ≅ N.pair) : (surfaceIso e).inv = e.inv.right.left := (rfl)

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
  exact IsClosedImmersion.existsUnique_arrowIso_of_comap_ker M.pair N.pair g hover
    (by simpa only [pair_hom_left_ker] using hker)

/-- The boundary isomorphism underlying an isomorphism of surface pairs. -/
def boundaryIso (e : M.pair ≅ N.pair) : M.boundary ≅ N.boundary :=
  (Arrow.leftFunc ⋙ Over.forget S).mapIso e

/-- The boundary map is the left component of the underlying arrow morphism. -/
theorem boundaryIso_hom (e : M.pair ≅ N.pair) : (boundaryIso e).hom = e.hom.left.left := (rfl)

/-- The inverse boundary map is the left component of the inverse arrow morphism. -/
theorem boundaryIso_inv (e : M.pair ≅ N.pair) : (boundaryIso e).inv = e.inv.left.left := (rfl)

instance (e : M.pair ≅ N.pair) : (surfaceIso e).hom.IsOver S :=
  ⟨Over.w e.hom.right⟩

/-- An isomorphism of surface pairs intertwines the two boundary immersions. -/
@[reassoc]
theorem boundaryIso_hom_comp (e : M.pair ≅ N.pair) :
    (boundaryIso e).hom ≫ N.boundaryι = M.boundaryι ≫ (surfaceIso e).hom :=
  congrArg (fun f ↦ f.left) (Arrow.w e.hom)

/-- The inverse of a surface pair isomorphism intertwines the two boundary immersions. -/
@[reassoc]
theorem boundaryIso_inv_comp (e : M.pair ≅ N.pair) :
    (boundaryIso e).inv ≫ M.boundaryι = N.boundaryι ≫ (surfaceIso e).inv :=
  congrArg (fun f ↦ f.left) (Arrow.w e.inv)

/-- A surface pair isomorphism pulls the ideal of the target boundary back to
the ideal of the source boundary. -/
@[simp]
theorem comap_boundaryIdeal_surfaceIso (e : M.pair ≅ N.pair) :
    N.boundaryIdeal.comap (surfaceIso e).hom = M.boundaryIdeal := by
  simpa only [surfaceIso_hom, pair_hom_left_ker] using comap_ker_arrowIso e

instance (e : M.pair ≅ N.pair) : (boundaryIso e).hom.IsOver S :=
  ⟨Over.w e.hom.left⟩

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

/-- The inverse of a surface pair isomorphism pulls the source boundary ideal back to the
target boundary ideal. -/
@[simp]
theorem comap_boundaryIdeal_surfaceIso_inv (e : M.pair ≅ N.pair) :
    M.boundaryIdeal.comap (surfaceIso e).inv = N.boundaryIdeal := by
  simpa only [← Iso.symm_hom, ← surfaceIso_symm] using
    comap_boundaryIdeal_surfaceIso (M := N) (N := M) e.symm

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

local notation "classOf(" h ")" => (LineBundleClass.mk (IsEffectiveCartier.toInvertibleSheaf h))⁻¹

/-- Picard pullback along an isomorphism of surface pairs takes the line-bundle
class of the total target boundary to that of the total source boundary. -/
theorem pullback_boundaryLineBundleClass (e : M.pair ≅ N.pair)
    (hM : M.boundaryIdeal.IsEffectiveCartier) (hN : N.boundaryIdeal.IsEffectiveCartier) :
    LineBundleClass.pullback (surfaceIso e).hom classOf(hN) = classOf(hM) := by
  let hc := hN.comap (surfaceIso e).hom
  rw [LineBundleClass.pullback_inv, hN.pullback_mk_toInvertibleSheaf hc,
    LineBundleClass.mk_toInvertibleSheaf_congr hc hM
      (comap_boundaryIdeal_surfaceIso e)]

variable (P : SurfacePair k) [PrestableFamily (P.boundary ↘ Spec (.of k))]

/-- The subscheme of a prestable boundary is at worst nodal over the ground field. -/
theorem boundaryIdeal_nodal :
    AtWorstNodalOfRelativeDimensionOne (P.boundaryι ≫ (P.surface ↘ S)) := by
  rw [← over_eq_subschemeι_comp]
  exact PrestableFamily.atWorstNodalOfRelativeDimensionOne

/-- The closed nodal boundary of a surface defines an effective Cartier ideal. -/
theorem isEffectiveCartier_boundaryIdeal : P.boundaryIdeal.IsEffectiveCartier :=
  P.boundaryIdeal.isEffectiveCartier_of_prestable (k := k)

/-- The line bundle of the total boundary divisor on the ambient surface. -/
abbrev boundaryLineBundleClass : LineBundleClass P.surface :=
  classOf(P.isEffectiveCartier_boundaryIdeal)

/-- The support of a prestable boundary is connected. -/
theorem isConnected_support_boundaryIdeal :
    _root_.IsConnected (P.boundaryIdeal.support : Set P.surface) := by
  let : ConnectedSpace P.boundary :=
    GeometricallyConnected.connectedSpace_of_subsingleton (P.boundary ↘ S)
  simpa only [range_subschemeι] using isConnected_range P.boundaryι.continuous

end SurfacePair

end QPainleve
