/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Gluing
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-! # Glued lattices and extension tests under arbitrary base change -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "T(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "p" => baseChangeProjection R S
local notation "E(" L ")" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (Equivalence.inverse (torusLatticeEquivalence R)) L)
local notation "B(" L ")" => Functor.obj (pullback p) E(L)

variable (L : TorusLattices R)

/-- The torus is preserved by arbitrary base change. -/
theorem baseChangeProjection_preimage_inf_basicOpen_coord :
    (p) ⁻¹ᵁ T(R) = T(S) := by
  rw [Scheme.Hom.preimage_inf, baseChangeProjection_preimage_basicOpen_coord,
    baseChangeProjection_preimage_basicOpen_coord]

/-- A pole ideal cutting out the complement of the torus retains this
property under arbitrary coefficient extension. -/
theorem compl_support_comap_baseChangeProjection {I : (projectiveLine R).IdealSheafData}
    (hI : I.support.compl = T(R)) :
    (I.comap p).support.compl = T(S) := by
  rw [I.compl_support_comap, hI, baseChangeProjection_preimage_inf_basicOpen_coord]

local notation "h" => Eq.ge (baseChangeProjection_preimage_inf_basicOpen_coord (R := R) S)

/-- Evaluate the original overlap module in the torus sections of the base
changed bundle, semilinearly over the induced map of torus rings. -/
def pullbackGluedSection :
    L.obj.overlap →ₛₗ[((p).appLE T(R) T(S) h).hom] Γ(B(L), T(S)) :=
  ((p).pullbackSectionsLE E(L) T(R) T(S) h).comp (gluedTorusEquiv R L).symm.toLinearMap

/-- Re-expressing a section of the glued bundle in the original coordinates
before base change gives its ordinary pullback. -/
@[simp] theorem pullbackGluedSection_gluedTorusEquiv (x : Γ(E(L), T(R))) :
    pullbackGluedSection S L (gluedTorusEquiv R L x) =
      (p).pullbackSectionsLE E(L) T(R) T(S) h x := by
  simp [pullbackGluedSection]

/-- Pulling back glued sections commutes with morphisms of torus lattices. -/
@[simp] theorem pullbackGluedSection_naturality {K : TorusLattices R} (f : L ⟶ K)
    (x : L.obj.overlap) :
    ((pullback p).map ((torusLatticeEquivalence R).inverse.map f).hom).app T(S)
      (pullbackGluedSection S L x) = pullbackGluedSection S K (f.hom.linear x) := by
  obtain ⟨y, rfl⟩ := (gluedTorusEquiv R L).surjective x
  rw [← gluedTorusEquiv_naturality, pullbackGluedSection_gluedTorusEquiv,
    pullbackGluedSection_gluedTorusEquiv, Scheme.Hom.pullbackSectionsLE_naturality]

/-- Pulling a lattice generator to the new torus gives the restriction of
the corresponding pulled back chart section. -/
theorem pullbackGluedSection_res (i : Fin 2) (x : L.obj.chart i) :
    pullbackGluedSection S L (L.obj.res i x) =
      (B(L)).presheaf.map (homOfLE (inf_basicOpen_coord_le S i)).op
        ((p).pullbackSectionsLE E(L) D(R, i) D(S, i)
          (baseChangeProjection_preimage_basicOpen_coord R S i).ge
          ((gluedChartEquiv R L i).symm x)) := by
  rw [pullbackGluedSection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    gluedTorusEquiv_symm_res, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    Scheme.Hom.pullbackSectionsLE_map]

/-- On the overlap, sections of the base changed bundle are obtained by scalar
extension of the original common module. -/
theorem isBaseChange_pullbackGluedSection :
    let := ((p).appLE T(R) T(S) h).hom.toAlgebra
    let := Module.compHom Γ(B(L), T(S)) ((p).appLE T(R) T(S) h).hom
    let := IsScalarTower.of_compHom Γ(projectiveLine R, T(R))
      Γ(projectiveLine S, T(S)) Γ(B(L), T(S))
    IsBaseChange Γ(projectiveLine S, T(S))
      ((pullbackGluedSection S L).toLinearMapOfCompHom fun _ _ ↦ rfl) := by
  intro _ _ _
  have hb := (p).isBaseChange_pullbackSectionsLE_appLE E(L)
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    ((isAffineOpen_basicOpen_coord S 0).inf (isAffineOpen_basicOpen_coord S 1)) h
  convert IsBaseChange.comp_equiv (gluedTorusEquiv R L).symm _ hb using 1
  ext x
  simp [pullbackGluedSection]

/-- On either chart, the base changed lattice is the span over the new chart
ring of the *original* lattice, evaluated on the new torus. -/
theorem chartRange_pullback_glued (i : Fin 2) :
    let := (B(L)).restrictionModule (inf_basicOpen_coord_le S i)
    chartRange S B(L) i = (Submodule.span Γ(projectiveLine S, D(S, i))
      (pullbackGluedSection S L '' Set.range (L.obj.res i)) : Set Γ(B(L), T(S))) := by
  have hr := range_map_pullback_eq_span_image p E(L) (isAffineOpen_basicOpen_coord R i)
    (isAffineOpen_basicOpen_coord S i) (baseChangeProjection_preimage_basicOpen_coord R S i).ge
    h (inf_basicOpen_coord_le R i) (inf_basicOpen_coord_le S i)
  have hi := image_gluedTorusEquiv_symm_range R L i
  unfold chartRange at hi
  rw [← hi, Set.image_image] at hr
  exact hr

/-- A torus isomorphism first given over the test algebra extends uniquely
precisely when it carries each original lattice into the new target chart
and the inverse satisfies the reverse test. -/
theorem existsUnique_iso_appₗ_eq_iff_forall_pullbackGluedSection (K : TorusLattices R)
    (e : Γ(B(L), T(S)) ≃ₗ[Γ(projectiveLine S, T(S))] Γ(B(K), T(S))) :
    (∃! φ : B(L) ≅ B(K), φ.hom.appₗ T(S) = e.toLinearMap) ↔
      ∀ i, (∀ x, e (pullbackGluedSection S L (L.obj.res i x)) ∈ chartRange S B(K) i) ∧
        ∀ x, e.symm (pullbackGluedSection S K (K.obj.res i x)) ∈ chartRange S B(L) i := by
  have hi (A : TorusLattices R) :=
    injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree S
      (isFiniteLocallyFree_pullback p ((torusLatticeEquivalence R).inverse.obj A).property)
  rw [existsUnique_iso_appₗ_eq_iff_mapsTo_pullbackSectionsLE p E(L) h
    (isAffineOpen_basicOpen_coord R) (isAffineOpen_basicOpen_coord S)
    (iSup_basicOpen_coord_eq_top S)
    ((isAffineOpen_basicOpen_coord S 0).inf (isAffineOpen_basicOpen_coord S 1))
    (inf_basicOpen_coord_le R) (inf_basicOpen_coord_le S)
    (fun i ↦ (baseChangeProjection_preimage_basicOpen_coord R S i).ge) E(K) (hi L) (hi K)]
  refine forall_congr' fun i ↦ ?_
  have hL := image_gluedTorusEquiv_symm_range R L i
  have hK := image_gluedTorusEquiv_symm_range R K i
  unfold chartRange at hL hK
  rw [← hL, ← hK, Set.mapsTo_image_iff, Set.mapsTo_image_iff]
  simp only [Set.mapsTo_range_iff, Function.comp_apply, pullbackGluedSection,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

section Twists

open Proj.twistingSheaf

variable (R) (n : ℤ)
local notation "𝒪" => Proj.twistingSheaf
  (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "gen(" i ")" =>
  chartGenerator n (coord R i) (coord_mem R i) T(R) (inf_basicOpen_coord_le R i)

/-- The comparison for coefficient extension preserves both torus frames. -/
@[simp] theorem pullbackBaseChangeProjectionTwistingSheafIso_hom_app_torus (i : Fin 2) :
    (pullbackBaseChangeProjectionTwistingSheafIso R S n).hom.app T(S)
        ((p).pullbackSectionsLE 𝒪 T(R) T(S) h gen(i)) =
      chartGenerator n (coord S i) (coord_mem S i) T(S) (inf_basicOpen_coord_le S i) := by
  have he := res_chartGenerator n (coord R i) (coord_mem R i) D(R, i) le_rfl
    (homOfLE (inf_basicOpen_coord_le R i))
  rw [← he, Scheme.Hom.pullbackSectionsLE_map, Scheme.Hom.pullbackSectionsLE_apply,
    Hom.naturality_apply, pullbackBaseChangeProjectionTwistingSheafIso_hom_app_generator,
    res_chartGenerator]
  rw [baseChangeProjection_preimage_basicOpen_coord]
  exact inf_basicOpen_coord_le S i

end Twists

end TauCeti.AlgebraicGeometry.projectiveLine
