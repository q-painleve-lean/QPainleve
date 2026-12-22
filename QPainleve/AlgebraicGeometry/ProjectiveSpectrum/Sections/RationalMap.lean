/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Sections.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import Mathlib.AlgebraicGeometry.Birational.Composition
import QPainleve.AlgebraicGeometry.LineBundle.SectionExtension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Global sections representing rational maps to projective space

A finite family of sections of a line bundle defines a partial map on the nonvanishing
open of any one of its sections that is nonzero at the generic point. Conversely, on a
quasi-compact, quasi-separated integral scheme with an ample line bundle, every rational
map to finite-dimensional projective space over the base has such a presentation.
Presentations are compared along maps of line bundles and pulled back along dominant morphisms.
The sections give the linear system used to study the base points of the specified map.

The construction clears the denominators of the normalized coordinates on one affine
open and extends them using `Scheme.Modules.exists_sections_mul_tensorPow`, a finite-family
form of the extension principle of the Stacks Project, Lemma 28.18.2 (tag 01PW).
-/

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.MvPolynomial

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "c[" f "]" =>
  CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso _) ≫ Scheme.Hom.appTop f)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {R ι : Type u} [CommRing R] {X : Scheme.{u}} (L : InvertibleSheaf X)
  (f : X ⟶ Spec (.of R)) (s : ι → Γ(L.obj, ⊤))

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R
local notation "ℙ" => Proj 𝒜
local notation "D[" i "]" => L.obj.nonvanishingLocus (s i)

/-- A family of global sections represents a partial projective map on the nonvanishing
open of a chosen section whenever that open is dense. -/
def partialMapToProjectiveSpace (i : ι) (hi : Dense (D[i] : Set X)) : X.PartialMap ℙ where
  domain := D[i]
  dense_domain := hi
  hom := L.localProjectiveMap s c[f] i

/-- The chosen section's nonvanishing locus is the domain of this representative. -/
@[simp]
theorem partialMapToProjectiveSpace_domain (i : ι) (hi : Dense (D[i] : Set X)) :
    (L.partialMapToProjectiveSpace f s i hi).domain = D[i] := (rfl)

/-- The representing morphism is the local projective map of the chosen section. -/
theorem partialMapToProjectiveSpace_hom (i : ι) (hi : Dense (D[i] : Set X)) :
    (L.partialMapToProjectiveSpace f s i hi).hom =
      X.homOfLE (L.partialMapToProjectiveSpace_domain f s i hi).le ≫
        L.localProjectiveMap s c[f] i := by
  simp [partialMapToProjectiveSpace]

/-- The partial map given by projective sections preserves the base morphism. -/
instance isOver_partialMapToProjectiveSpace (i : ι) (hi : Dense (D[i] : Set X)) :
    (L.partialMapToProjectiveSpace f s i hi).IsOver f (Proj.toSpecCoeff 𝒜) :=
  ⟨L.localProjectiveMap_appTop_toSpecCoeff s f i⟩

/-- Choosing a different dense coordinate open gives the same rational map. -/
theorem toRationalMap_partialMapToProjectiveSpace_eq (i j : ι)
    (hi : Dense (D[i] : Set X)) (hj : Dense (D[j] : Set X)) :
    (L.partialMapToProjectiveSpace f s i hi).toRationalMap =
      (L.partialMapToProjectiveSpace f s j hj).toRationalMap := by
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  exact ⟨D[i] ⊓ D[j], hi.inter_of_isOpen_left hj (D[i]).isOpen,
    inf_le_left, inf_le_right, L.localProjectiveMap_compat s c[f] i j⟩

/-- When the sections generate everywhere, the partial map represents their projective
morphism. -/
theorem toRationalMap_partialMapToProjectiveSpace (h : ⨆ i, D[i] = ⊤)
    (i : ι) (hi : Dense (D[i] : Set X)) :
    (L.partialMapToProjectiveSpace f s i hi).toRationalMap =
      (L.projectiveMap s c[f] h).toRationalMap := by
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  refine ⟨D[i], hi, by simp, le_top, ?_⟩
  -- Both restrictions have source the chosen coordinate open.
  change X.homOfLE (le_rfl : D[i] ≤ D[i]) ≫ L.localProjectiveMap s c[f] i =
    X.homOfLE (le_top : D[i] ≤ ⊤) ≫ X.topIso.hom ≫ L.projectiveMap s c[f] h
  simp

variable {L} in
/-- When a map of line bundles takes one indexed family of sections to the other, the two
projective presentations give the same rational map on a common dense coordinate chart. -/
theorem toRationalMap_partialMapToProjectiveSpace_eq_of_hom
    {N : InvertibleSheaf X} (t : ι → Γ(N.obj, ⊤)) (φ : L.obj ⟶ N.obj)
    (hφ : ∀ j, φ.app ⊤ (s j) = t j) (i : ι) (hs : Dense (D[i] : Set X))
    (ht : Dense (N.obj.nonvanishingLocus (t i) : Set X)) :
    (L.partialMapToProjectiveSpace f s i hs).toRationalMap =
      (N.partialMapToProjectiveSpace f t i ht).toRationalMap := by
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  refine ⟨D[i] ⊓ N.obj.nonvanishingLocus (t i), hs.inter_of_isOpen_left ht (D[i]).isOpen,
    inf_le_left, inf_le_right, homOfLE_localProjectiveMap_eq _ inf_le_left inf_le_right
      fun j ↦ ?_⟩
  have hmap (W : X.Opens) (k : ι) : φ.app W (L.obj.presheaf.map W.leTop.op (s k)) =
      N.obj.presheaf.map W.leTop.op (t k) := by
    simpa only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op, hφ] using
      φ.mapPresheaf.naturality_apply W.leTop.op (s k)
  rw [eq_map_sectionRatio_iff, ← hmap, ← hmap, ← Scheme.Modules.Hom.app_smul,
    L.map_sectionRatio_smul]

/-- Pulling back the line bundle and its sections gives a presentation of the
precomposition of the original rational map by the dominant morphism. -/
theorem toRationalMap_partialMapToProjectiveSpace_pullback {Y : Scheme.{u}}
    [PreirreducibleSpace Y] [Nonempty X] (g : Y ⟶ X) [IsDominant g]
    {t : ι → Γ(((pullback g).obj L).obj, ⊤)}
    (ht : ∀ j, t j = g.pullbackSectionsLE L.obj ⊤ ⊤ g.preimage_top.ge (s j))
    (i : ι) (hi : Dense (D[i] : Set X))
    (hd : Dense (((pullback g).obj L).obj.nonvanishingLocus (t i) : Set Y)) :
    (((pullback g).obj L).partialMapToProjectiveSpace (g ≫ f) t i hd).toRationalMap =
      g.toRationalMap.comp (L.partialMapToProjectiveSpace f s i hi).toRationalMap := by
  let N := (pullback g).obj L
  let p := L.partialMapToProjectiveSpace f s i hi
  let q := N.partialMapToProjectiveSpace (g ≫ f) t i hd
  have hE : N.obj.nonvanishingLocus (t i) = g ⁻¹ᵁ D[i] := by
    rw [ht i]
    exact (g.nonvanishingLocus_pullbackSectionsLE (M := L.obj) g.preimage_top.ge (s i)).trans
      (top_inf_eq _)
  have hc : c[g ≫ f] = g.appTop.hom.comp c[f] := by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc]
  change q.toRationalMap = g.toPartialMap.toRationalMap.comp p.toRationalMap
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hdom : (g.toPartialMap.comp p).domain = N.obj.nonvanishingLocus (t i) := by
    rw [Scheme.PartialMap.comp_domain, hE]
    change (⊤ : Y.Opens).ι ''ᵁ (Y.topIso.hom ≫ g) ⁻¹ᵁ D[i] = g ⁻¹ᵁ D[i]
    rw [Scheme.Hom.comp_preimage, Scheme.topIso_hom, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, top_inf_eq]
  refine ⟨N.obj.nonvanishingLocus (t i), hd, le_rfl, hdom.ge, ?_⟩
  let U := g.toPartialMap.hom ⁻¹ᵁ p.domain
  let V := g.toPartialMap.domain.ι ''ᵁ U
  have hle : N.obj.nonvanishingLocus (t i) ≤ V :=
    ((Scheme.PartialMap.comp_domain g.toPartialMap p).symm.trans hdom).ge
  let b := (g.toPartialMap.domain.ι.isoImage U).inv ≫ g.toPartialMap.hom ∣_ p.domain
  have hb : b ≫ p.domain.ι = V.ι ≫ g := by
    dsimp only [b]
    rw [Category.assoc, morphismRestrict_ι]
    change (g.toPartialMap.domain.ι.isoImage U).inv ≫ U.ι ≫ g.toPartialMap.domain.ι ≫ g = _
    rw [Scheme.Opens.isoImage_ι_inv_ι_assoc, Scheme.homOfLE_ι_assoc]
  have hres : Y.homOfLE hle ≫ b = g.resLE D[i] _ hE.le := by
    apply (cancel_mono (D[i]).ι).mp
    refine (Category.assoc _ _ _).trans ((congrArg (Y.homOfLE hle ≫ ·) hb).trans ?_)
    rw [Scheme.homOfLE_ι_assoc, Scheme.Hom.resLE_comp_ι]
  change Y.homOfLE le_rfl ≫ N.localProjectiveMap t c[g ≫ f] i =
    Y.homOfLE hdom.ge ≫ (g.toPartialMap.comp p).hom
  rw [Scheme.homOfLE_rfl, Category.id_comp, hc, ← L.resLE_localProjectiveMap s c[f] g i hE.le
    (L.appLE_sectionRatio s g ht i · hE.le), ← hres, Scheme.PartialMap.comp_hom]
  exact Category.assoc _ _ _

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry.Scheme.RationalMap

variable {R ι : Type u} [CommRing R] {X : Scheme.{u}} [IsIntegral X] [CompactSpace X]
  [QuasiSeparatedSpace X] [Finite ι]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule ι R

/-- Every rational map over the coefficient ring to polynomial projective space is
represented by global sections of a line bundle, provided the source has an ample
line bundle. The partial map uses a coordinate section that is nonzero at the
generic point and represents the specified rational map. -/
theorem exists_projective_section_presentation (g : X ⤏ Proj 𝒜) (f : X ⟶ Spec (.of R))
    [g.IsOver f (Proj.toSpecCoeff 𝒜)] {A : LineBundleClass X} (hA : A.IsAmple) :
    ∃ (L : InvertibleSheaf X) (s : ι → Γ(L.obj, ⊤)) (i : ι)
      (hi : Dense (L.obj.nonvanishingLocus (s i) : Set X)),
      (L.partialMapToProjectiveSpace f s i hi).toRationalMap = g := by
  obtain ⟨p, hp, rfl⟩ := g.exists_partialMap_over f (Proj.toSpecCoeff 𝒜)
  let F := p.fromFunctionField
  let z : Spec X.functionField := (⊥ : PrimeSpectrum X.functionField)
  have hF : F ≫ Proj.toSpecCoeff 𝒜 = X.fromSpecStalk (genericPoint X) ≫ f := by
    simp only [F, PartialMap.fromSpecStalkOfMem, Category.assoc,
      PartialMap.over p f (Proj.toSpecCoeff 𝒜), Opens.fromSpecStalkOfMem_ι_assoc]
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    ((Proj.iSup_basicOpen_X_eq_top R ι).ge (Opens.mem_top (F z)))
  let P := Proj.basicOpen 𝒜 (MvPolynomial.X i)
  have hFP : ⊤ ≤ F ⁻¹ᵁ P := fun y _ ↦
    (Subsingleton.elim z y : (z : PrimeSpectrum X.functionField) = y) ▸ hi
  let c (j : ι) : X.functionField := (Scheme.ΓSpecIso X.functionField).hom
    (F.appLE P ⊤ hFP (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayXRatio i j)))
  have hci : c i = 1 := by simp [c, awayXRatio_self]
  obtain ⟨L, s, hD, hs⟩ := Scheme.Modules.exists_global_sections_of_ratios hA c i hci
  let D := L.obj.nonvanishingLocus (s i)
  have hdense : Dense (D : Set X) := D.isOpen.dense ⟨_, hD⟩
  refine ⟨L, s, i, hdense, RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
  rw [RationalMap.fromFunctionField_toRationalMap, RationalMap.fromFunctionField_toRationalMap]
  let G := D.fromSpecStalkOfMem _ hD ≫ L.localProjectiveMap s c[f] i
  have hG : (L.partialMapToProjectiveSpace f s i hdense).fromFunctionField = G := rfl
  have hlocal : ⊤ ≤ L.localProjectiveMap s c[f] i ⁻¹ᵁ P := by
    rw [L.localProjectiveMap_preimage_basicOpen]
    simp
  have hGP : ⊤ ≤ G ⁻¹ᵁ P := fun y _ ↦ hlocal (Opens.mem_top _)
  rw [hG]
  refine Hom.ext_of_appLE_away_generators (I := Unit) G F ?_ (fun _ ↦ MvPolynomial.X i)
    (fun _ ↦ 1) (fun _ ↦ MvPolynomial.X_mem_homogeneousSubmodule i) (fun _ ↦ one_pos)
    (fun _ ↦ ⊤) (by simp) (fun _ ↦ hGP) (fun _ ↦ hFP) (fun _ ↦ Set.range (awayXRatio i))
    (fun _ ↦ adjoin_range_awayXRatio i) fun _ ↦ Set.eqOn_range.mpr (funext fun j ↦ ?_)
  · rw [hF, Category.assoc, L.localProjectiveMap_appTop_toSpecCoeff,
      Opens.fromSpecStalkOfMem_ι_assoc]
  · have hgerm : D.topIso.inv ≫ (D.fromSpecStalkOfMem _ hD).appTop =
        X.presheaf.germ D _ hD ≫ (Scheme.ΓSpecIso _).inv := by
      have h := congrArg (fun m ↦ (Scheme.ΓSpecIso _).inv ≫ m.appTop)
        (D.fromSpecStalkOfMem_toSpecΓ _ hD)
      simpa only [Hom.comp_appTop, Opens.toSpecΓ_appTop, Category.assoc, Iso.inv_hom_id_assoc,
        ← ΓSpecIso_inv_naturality] using h
    have hG' := ConcreteCategory.congr_hom (Hom.appLE_comp_appLE (D.fromSpecStalkOfMem _ hD)
      (L.localProjectiveMap s c[f] i) P ⊤ ⊤ hlocal le_top)
      (Proj.awayToSection 𝒜 (MvPolynomial.X i) (awayXRatio i j))
    refine hG'.symm.trans ?_
    rw [ConcreteCategory.comp_apply, L.localProjectiveMap_appLE_awayXRatio]
    have hr := ConcreteCategory.congr_hom hgerm (L.sectionRatio s i j)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hs j] at hr
    refine (ConcreteCategory.congr_hom (Hom.appLE_eq_app _) _).trans (hr.trans ?_)
    exact Iso.hom_inv_id_apply _ _

end AlgebraicGeometry.Scheme.RationalMap
