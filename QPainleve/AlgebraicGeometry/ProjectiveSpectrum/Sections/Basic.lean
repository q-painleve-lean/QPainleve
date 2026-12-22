/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Thin

/-!
# Local projective maps defined by sections of a line bundle

Tau Ceti's `InvertibleSheaf.localProjectiveMap` is the morphism to projective space defined
by a family of sections on the nonvanishing locus of one of them. The sections need not
generate the line bundle away from that locus. This file computes these morphisms on
standard opens, compares the maps of two families with equal section ratios, and shows
that they commute with pullback.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {R ι : Type u} [CommRing R]
  (s : ι → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R
local notation "D[" i "]" => L.obj.nonvanishingLocus (s i)

private theorem localProjectiveMap_eq_fromOfGlobalSections (i : ι) :
    L.localProjectiveMap s c i = Proj.fromOfGlobalSections 𝒜 (L.coordinateRingHom s c i)
      (L.map_irrelevant_coordinateRingHom_eq_top s c i) :=
  (L.localProjectiveMap_eq s c i).trans
    (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift _ _ _ _ _).symm

/-- The local projective map lies over the morphism defining its coefficients. -/
@[reassoc]
theorem localProjectiveMap_appTop_toSpecCoeff (f : X ⟶ Spec (.of R)) (i : ι) :
    L.localProjectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom i ≫
      Proj.toSpecCoeff 𝒜 = (D[i]).ι ≫ f := by
  have hf : X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f := by
    simp [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
  conv_rhs => rw [← hf]
  rw [localProjectiveMap_eq_fromOfGlobalSections, Proj.fromOfGlobalSections_toSpecCoeff,
    Scheme.toSpecΓ_naturality_assoc]
  simp only [← Spec.map_comp, MvPolynomial.algebraMap_eq]
  congr 2
  ext r
  simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    coordinateRingHom_C, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
  exact X.presheaf.map_map_apply _ _ _ _

/-- The inverse image of a coordinate open under a local projective map is the
restriction of the corresponding nonvanishing locus. -/
theorem localProjectiveMap_preimage_basicOpen (i j : ι) :
    L.localProjectiveMap s c i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) =
      (D[i]).ι ⁻¹ᵁ D[j] := by
  apply (D[i]).ι.image_injective
  dsimp only
  rw [localProjectiveMap_eq_fromOfGlobalSections,
    Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos
      (MvPolynomial.X_mem_homogeneousSubmodule j), coordinateRingHom_X,
    Scheme.Opens.ι_image_basicOpen_topIso_inv, L.basicOpen_sectionRatio,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]

/-- A local projective map pulls back the coordinate ratio `Xⱼ / Xᵢ` to the ratio of the
corresponding sections. -/
theorem localProjectiveMap_appLE_awayXRatio (i j : ι)
    (h : ⊤ ≤ L.localProjectiveMap s c i ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)) :
    (L.localProjectiveMap s c i).appLE (Proj.basicOpen 𝒜 (MvPolynomial.X i)) ⊤ h
        (Proj.awayToSection 𝒜 (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i j)) =
      (D[i]).topIso.inv (L.sectionRatio s i j) := by
  have hr := DFunLike.congr_fun (RingHom.lift_comp_aeval_awayXRatio
    (L.coordinateRingHom s c i) i (L.coordinateRingHom_X_self s c i)) (MvPolynomial.X j)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
    L.coordinateRingHom_X] at hr
  rw [L.localProjectiveMap_appLE_awayToSection, hr]

variable {L s} in
/-- Families of sections with the same ratios on an open define the same local projective
map there. -/
theorem homOfLE_localProjectiveMap_eq {N : InvertibleSheaf X} {t : ι → Γ(N.obj, ⊤)}
    {W : X.Opens} {i : ι} (hs : W ≤ D[i]) (ht : W ≤ N.obj.nonvanishingLocus (t i))
    (h : ∀ j, X.presheaf.map (homOfLE hs).op (L.sectionRatio s i j) =
      X.presheaf.map (homOfLE ht).op (N.sectionRatio t i j)) :
    X.homOfLE hs ≫ L.localProjectiveMap s c i = X.homOfLE ht ≫ N.localProjectiveMap t c i := by
  have he : (X.homOfLE hs).appTop.hom.comp (L.coordinateRingHom s c i) =
      (X.homOfLE ht).appTop.hom.comp (N.coordinateRingHom t c i) := by
    simp only [coordinateRingHom_restrict, h]
  simp only [localProjectiveMap_eq_fromOfGlobalSections, Proj.fromOfGlobalSections_naturality, he]

/-- Local projective maps commute with a morphism that identifies the ratios of the sections. -/
@[reassoc]
theorem resLE_localProjectiveMap {Y : Scheme.{u}} (g : Y ⟶ X) {N : InvertibleSheaf Y}
    {t : ι → Γ(N.obj, ⊤)} (i : ι) (h : N.obj.nonvanishingLocus (t i) ≤ g ⁻¹ᵁ D[i])
    (hr : ∀ j, g.appLE D[i] (N.obj.nonvanishingLocus (t i)) h (L.sectionRatio s i j) =
      N.sectionRatio t i j) :
    g.resLE D[i] (N.obj.nonvanishingLocus (t i)) h ≫ L.localProjectiveMap s c i =
      N.localProjectiveMap t (g.appTop.hom.comp c) i := by
  have he : (g.resLE D[i] (N.obj.nonvanishingLocus (t i)) h).appTop.hom.comp
      (L.coordinateRingHom s c i) = N.coordinateRingHom t (g.appTop.hom.comp c) i := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, coordinateRingHom_C, coordinateRingHom_C, RingHom.comp_apply]
      refine (g.resLE_appTop_topIso_inv h _).trans (congrArg _ ?_)
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE]
      rfl
    · intro j
      rw [RingHom.comp_apply, coordinateRingHom_X, coordinateRingHom_X, ← hr]
      exact g.resLE_appTop_topIso_inv h _
  simp only [localProjectiveMap_eq_fromOfGlobalSections, Proj.fromOfGlobalSections_naturality, he]

/-- The ratio of two pulled-back sections is the pullback of their ratio. -/
theorem appLE_sectionRatio {Y : Scheme.{u}} (g : Y ⟶ X) {t : ι → Γ(((pullback g).obj L).obj, ⊤)}
    (ht : ∀ j, t j = g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge (s j)) (i j : ι)
    (h : ((pullback g).obj L).obj.nonvanishingLocus (t i) ≤ g ⁻¹ᵁ D[i]) :
    g.appLE D[i] _ h (L.sectionRatio s i j) = ((pullback g).obj L).sectionRatio t i j := by
  have hsec (k : ι) : ((pullback g).obj L).sectionOnNonvanishing t i k =
      g.pullbackSectionsLE L.obj D[i] _ h (L.sectionOnNonvanishing s i k) := by
    rw [sectionOnNonvanishing_def, sectionOnNonvanishing_def, ht k]
    exact (g.presheaf_map_pullbackSectionsLE L.obj _ _ _ _ _).trans
      (g.pullbackSectionsLE_map L.obj _ _ _ _ _ _).symm
  rw [eq_sectionRatio_iff, hsec i, hsec j, ← L.sectionRatio_smul s i j]
  exact (map_smulₛₗ (g.pullbackSectionsLE L.obj D[i] _ h) _ _).symm

end TauCeti.AlgebraicGeometry.InvertibleSheaf
