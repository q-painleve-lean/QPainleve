/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fppf.Product
import QPainleve.AlgebraicGeometry.FunctorOfPoints.Site.Fppf.Local
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import QPainleve.CategoryTheory.Sites.CoverPreserving

/-! # Presentations of sheaves on the big fppf site

A map of presheaves presents a sheaf if it becomes an isomorphism
after sheafification. When the source respects disjoint unions of
affines, one can test this on single algebra extensions.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u v

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]

local notation "J" => Scheme.fppfTopology.over (Spec (CommRingCat.of R))
local notation "Sp" => algSpec (CommRingCat.of R)

variable {F G : (CategoryTheory.Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type v} (p : F ⟶ G)

/-- Restricting a sheaf on the big fppf site to affine schemes gives
a sheaf for the algebraic fppf topology. -/
theorem isSheaf_algSpec_fppfTopologyAlgebraic (hG : Presieve.IsSheaf J G) :
    Presieve.IsSheaf (fppfTopologyAlgebraic R) ((Sp).op ⋙ G) := by
  rw [fppfTopologyAlgebraic_eq_fppfTopology]
  exact Functor.op_comp_isSheaf_of_isSheaf_type (Sp) (fppfTopology R) (K := J) hG

local notation "P" => Functor.whiskerLeft (Functor.op Sp) p

variable [PreservesFiniteProducts ((algSpec (CommRingCat.of R)).op ⋙ F)]

/-- Test whether a map on the big fppf site presents the associated sheaf
by two conditions on affine schemes. The two extensions may depend on the
equality or the section being tested. -/
theorem W_over_fppfTopology_iff_of_isSheaf
    [GrothendieckTopology.WEqualsLocallyBijective J (Type v)] (hG : Presieve.IsSheaf J G) :
    GrothendieckTopology.W J p ↔
      (∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op ((Sp).obj (op A)))), p.app _ x = p.app _ y →
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧
            F.map ((Sp).map f.op).op x = F.map ((Sp).map f.op).op y) ∧
      ∀ ⦃A : CommAlgCat.{u} R⦄ (y : G.obj (op ((Sp).obj (op A)))),
        ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
          f.hom.toRingHom.FinitePresentation ∧
            ∃ x, p.app _ x = G.map ((Sp).map f.op).op y := by
  have hc := Functor.IsDenseSubsite.coverPreserving (fppfTopology R) J (Sp)
  have := preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic
    (isSheaf_algSpec_fppfTopologyAlgebraic hG)
  rw [GrothendieckTopology.W_iff_isLocallyBijective,
    ← Presheaf.isLocallyInjective_whisker_iff _ _ _ p hc,
    ← Presheaf.isLocallySurjective_whisker_iff _ _ _ p hc,
    ← fppfTopologyAlgebraic_eq_fppfTopology,
    isLocallyInjective_fppfTopologyAlgebraic_iff, isLocallySurjective_fppfTopologyAlgebraic_iff]
  rfl

/-- Equality in the target can be tested after one fppf extension on
the source, for a locally injective map to a separated presheaf. -/
theorem app_eq_iff_exists_fppf_algSpec [Presheaf.IsLocallyInjective J p]
    (hG : Presieve.IsSeparated J G) {A : CommAlgCat.{u} R} (x y : F.obj (op ((Sp).obj (op A)))) :
    p.app _ x = p.app _ y ↔
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧
          F.map ((Sp).map f.op).op x = F.map ((Sp).map f.op).op y := by
  have : Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) P := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallyInjective_whisker _ J _ p
  apply app_eq_iff_exists_fppf (P) _ x y
  rw [fppfTopologyAlgebraic_eq_fppfTopology]
  exact (Functor.IsDenseSubsite.coverPreserving _ _ _).isSeparated hG

/-- Finitely many affine sections of a sheaf on the big fppf site lift
simultaneously along a locally surjective map after one fppf extension. -/
theorem exists_lifts_of_isLocallySurjective_algSpec [Presheaf.IsLocallySurjective J p]
    (hG : Presieve.IsSheaf J G) {A : CommAlgCat.{u} R} {ι : Type*} [_root_.Finite ι]
    (y : ι → G.obj (op ((Sp).obj (op A)))) :
    ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      f.hom.toRingHom.FinitePresentation ∧
      ∃ x : ι → F.obj (op ((Sp).obj (op B))),
        ∀ i, p.app _ (x i) = G.map ((Sp).map f.op).op (y i) := by
  have : Presheaf.IsLocallySurjective (fppfTopologyAlgebraic R) P := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallySurjective_whisker _ J _ p
  have := preservesFiniteProducts_of_isSheaf_fppfTopologyAlgebraic
    (isSheaf_algSpec_fppfTopologyAlgebraic hG)
  exact exists_lifts_of_isLocallySurjective_fppfTopologyAlgebraic (P) y

end TauCeti.CommAlgCat
