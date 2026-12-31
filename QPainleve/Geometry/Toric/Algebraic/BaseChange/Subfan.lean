/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Map
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Preimage
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.Basic

/-!
# Open subfans of toric schemes over a coefficient ring

A face-closed collection of cones gives an open subscheme of the toric scheme.
Restriction of a map of fans to a preimage subfan gives a pullback square of schemes.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i) (S : Set (PointedCone ℝ V)) (hS : S ⊆ Φ.cones)
  (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S)

local notation "Ψ" => (Φ.subfan S hS hface)
local notation "f" => (Φ.subfanInclusion S hS hface)

/-- On each cone chart, the map of a subfan inclusion is the ambient chart inclusion. -/
theorem affineChartι_comp_subfanInclusion_finiteFanSchemeHom
    (σ : (Ψ).cones) :
    (Ψ).affineChartι R σ ≫ (f).finiteFanSchemeHom R =
      Φ.affineChartι R ⟨σ.val, hS (by simpa only [subfan_cones] using σ.property)⟩ := by
  let τ : Φ.cones := ⟨σ.val, hS (by simpa only [subfan_cones] using σ.property)⟩
  have hmaps : Set.MapsTo (f).realMap (σ.val : Set V) (τ.val : Set V) := by
    simp only [subfanInclusion_realMap, LinearMap.id_coe]
    exact Set.mapsTo_id _
  rw [FanHom.affineChartι_comp_finiteFanSchemeHom R f σ τ hmaps]
  simp only [subfanInclusion_latticeMap, subfanInclusion_realMap,
    affineChartMap_id, Category.id_comp]
  rfl

private theorem subfanInclusion_finiteFanSchemeHom_injective :
    Function.Injective ((f).finiteFanSchemeHom R) := by
  intro x y hxy
  obtain ⟨σ, a, rfl⟩ := (Ψ).exists_affineChartι_apply_eq R x
  obtain ⟨τ, b, rfl⟩ := (Ψ).exists_affineChartι_apply_eq R y
  simp only [← Scheme.Hom.comp_apply,
    affineChartι_comp_subfanInclusion_finiteFanSchemeHom] at hxy
  apply ((Ψ).affineChartι_apply_eq_affineChartι_apply_iff R a b).mpr
  let σ' : Φ.cones := ⟨σ.val, hS (by simpa only [subfan_cones] using σ.property)⟩
  let τ' : Φ.cones := ⟨τ.val, hS (by simpa only [subfan_cones] using τ.property)⟩
  obtain ⟨z, hza, hzb⟩ :=
    (Φ.affineChartι_apply_eq_affineChartι_apply_iff R (σ := σ') (τ := τ') a b).mp hxy
  exact ⟨z, hza, hzb⟩

/-- The scheme of a subfan covers the union of its affine charts in the ambient scheme. -/
theorem range_subfanInclusion_finiteFanSchemeHom :
    Set.range ((f).finiteFanSchemeHom R) =
      ⋃ σ : (Ψ).cones,
        Set.range (Φ.affineChartι R
          ⟨σ.val, hS (by simpa only [subfan_cones] using σ.property)⟩) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨σ, z, rfl⟩ := (Ψ).exists_affineChartι_apply_eq R y
    refine Set.mem_iUnion.mpr ⟨σ, ⟨z, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, affineChartι_comp_subfanInclusion_finiteFanSchemeHom]
  · intro hx
    obtain ⟨σ, z, rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨(Ψ).affineChartι R σ z, ?_⟩
    rw [← Scheme.Hom.comp_apply, affineChartι_comp_subfanInclusion_finiteFanSchemeHom]

/-- The scheme of a face-closed subfan is an open subscheme of the ambient fan scheme. -/
instance isOpenImmersion_subfanInclusion_finiteFanSchemeHom :
    IsOpenImmersion ((f).finiteFanSchemeHom R) := by
  apply IsOpenImmersion.of_forall_source_exists _
    (Φ.subfanInclusion_finiteFanSchemeHom_injective R S hS hface)
  intro x
  obtain ⟨σ, y, hy⟩ := (Ψ).exists_affineChartι_apply_eq R x
  refine ⟨_, (Ψ).affineChartι R σ, inferInstance, ⟨y, hy⟩, ?_⟩
  rw [affineChartι_comp_subfanInclusion_finiteFanSchemeHom]
  infer_instance

end TauCeti.Toric.Fan

namespace TauCeti.Toric

universe u

variable (R : Type u) [CommRing R] {N N' : Type u} {V V' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V] [AddCommGroup V']
  [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}

/-- The preimage of a face chart cut out by a character is cut out by the pulled-back character. -/
theorem preimage_range_faceAffineChartMap_inf_ker {σ : PointedCone ℝ V} {τ : PointedCone ℝ V'}
    (hi : IsIntegralLattice i) (hi' : IsIntegralLattice i') (f : N →+ N') (g : V →ₗ[ℝ] V')
    (hfg : ∀ n, g (i n) = i' (f n)) (hστ : Set.MapsTo g σ τ) (hσ : σ.FG) (hτ : τ.FG)
    (m : dualSemigroup hi' τ) :
    affineChartMap R hi hi' f g hfg hστ ⁻¹'
        Set.range (faceAffineChartMap R hi'
          (PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup hi' m).1 m.property))) =
      Set.range (faceAffineChartMap R hi
        (PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup hi _).1
          (dualSemigroupMap hi hi' f g hfg hστ m).property))) := by
  ext x
  rw [Set.mem_preimage, range_faceAffineChartMap R hi' hτ _ m rfl,
    range_faceAffineChartMap R hi hσ _ _ rfl, affineChartMap_def, Spec.map_apply]
  change (single m (1 : R) ∉ Ideal.comap _ x.asIdeal) ↔ _
  rw [Ideal.mem_comap, CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mapDomainAlgHom_apply, mapDomain_single]
  rfl

namespace FanHom

variable {Φ : Fan i} {Ψ : Fan i'} (f : FanHom Φ Ψ)

private theorem exists_affineChartι_eq_of_finiteFanSchemeHom_mem (σ : Φ.cones)
    (y : affineChart R Φ.lattice σ.val) (τ : Ψ.cones)
    (hy : f.finiteFanSchemeHom R (Φ.affineChartι R σ y) ∈ Set.range (Ψ.affineChartι R τ)) :
    ∃ (σ' : Φ.cones) (y' : affineChart R Φ.lattice σ'.val),
      Φ.affineChartι R σ' y' = Φ.affineChartι R σ y ∧
        (f.leastCone σ'.property).IsFaceOf τ.val := by
  let υ : Ψ.cones := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
  have hυ := Ψ.isToricCone υ.property
  have hmaps : Set.MapsTo f.realMap (σ.val : Set V) (υ.val : Set V') :=
    fun x hx ↦ f.map_le_leastCone σ.property ⟨x, hx, rfl⟩
  let a := affineChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps
  obtain ⟨m, hm, hmυτ⟩ := hυ.rational.exists_mem_dualSemigroup_inf_ker_eq Ψ.lattice
    (Ψ.inf_isFaceOf_left υ.property τ.property)
  have hρ : (υ.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (Ψ.lattice.realCharacter m))).IsFaceOf
      υ.val := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Ψ.lattice m).1 hm)
  have hy' : a y ∈ Set.range (faceAffineChartMap R Ψ.lattice hρ) := by
    rw [← Scheme.Hom.comp_apply, f.affineChartι_comp_finiteFanSchemeHom R σ υ hmaps,
      Scheme.Hom.comp_apply] at hy
    have hυτ : Ψ.affineChartι R υ (a y) ∈ Set.range (Ψ.affineChartι R (υ ⊓ τ)) := by
      rw [← Ψ.range_affineChartι_inter R]
      exact ⟨⟨_, rfl⟩, hy⟩
    have hinf : υ ⊓ τ = ⟨_, Ψ.mem_of_isFaceOf υ.property hρ⟩ := Subtype.ext hmυτ.symm
    rw [hinf, ← Ψ.faceAffineChartMap_comp_affineChartι R hρ] at hυτ
    obtain ⟨z, hz⟩ := hυτ
    rw [Scheme.Hom.comp_apply] at hz
    exact ⟨z, (Ψ.affineChartι R υ).isOpenEmbedding.injective hz⟩
  change y ∈ affineChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps ⁻¹'
    Set.range (faceAffineChartMap R Ψ.lattice hρ) at hy'
  rw [preimage_range_faceAffineChartMap_inf_ker R Φ.lattice Ψ.lattice _ _ _ hmaps
    (Φ.isToricCone σ.property).fg hυ.fg ⟨m, hm⟩] at hy'
  obtain ⟨y', hy'⟩ := hy'
  have hσ' := PointedCone.isFaceOf_inf_ker ((mem_dualSemigroup Φ.lattice _).1
    (dualSemigroupMap Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps
      ⟨m, hm⟩).property)
  refine ⟨⟨_, Φ.mem_of_isFaceOf σ.property hσ'⟩, y', ?_, ?_⟩
  · rw [← hy', ← Scheme.Hom.comp_apply,
      Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨_, Φ.mem_of_isFaceOf σ.property hσ'⟩)]
  have hle : f.leastCone (Φ.mem_of_isFaceOf σ.property hσ') ≤ υ.val ⊓ τ.val := by
    rw [← hmυτ]
    refine f.leastCone_le _ (Ψ.mem_of_isFaceOf υ.property hρ) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨f.mapsTo_leastCone σ.property hx.1, ?_⟩
    have hx₂ := LinearMap.mem_ker.1 hx.2
    rwa [coe_dualSemigroupMap,
      Φ.lattice.realCharacter_comp Ψ.lattice f.latticeMap f.realMap f.map_lattice] at hx₂
  exact (Ψ.isFaceOf_of_le (Ψ.inf_mem υ.property τ.property) (f.leastCone_mem _) hle).trans
    (Ψ.inf_isFaceOf_right υ.property τ.property)

end FanHom

namespace FanHom

variable (R : Type u) [CommRing R] {N N' V V' : Type u}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup V] [AddCommGroup V']
  [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
  {Φ : Fan i} {Ψ : Fan i'} (f : FanHom Φ Ψ)

variable (S : Set (PointedCone ℝ V')) (hS : S ⊆ Ψ.cones)
  (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S)

local notation "preimageInclusion" => (Φ.subfanInclusion (f.preimageCones S)
  (f.preimageCones_subset S) (f.preimageCones_closedUnderFaces S hface))
local notation "targetInclusion" => (Ψ.subfanInclusion S hS hface)

/-- The morphism of a fan map restricts to the preimage of an open subfan. -/
theorem preimageSubfan_finiteFanSchemeHom_comp :
    (preimageInclusion).finiteFanSchemeHom R ≫ f.finiteFanSchemeHom R =
      (f.restrictToPreimage S hS hface).finiteFanSchemeHom R ≫
        (targetInclusion).finiteFanSchemeHom R := by
  rw [← finiteFanSchemeHom_comp, ← finiteFanSchemeHom_comp, subfanInclusion_comp_restrictToPreimage]

/-- The scheme of the preimage subfan is the inverse image of the open subscheme of the target. -/
theorem range_preimageSubfanInclusion_finiteFanSchemeHom :
    Set.range ((preimageInclusion).finiteFanSchemeHom R) =
      f.finiteFanSchemeHom R ⁻¹' Set.range ((targetInclusion).finiteFanSchemeHom R) := by
  rw [Fan.range_subfanInclusion_finiteFanSchemeHom, Fan.range_subfanInclusion_finiteFanSchemeHom]
  ext x
  simp only [Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨σ, y, rfl⟩
    have hσ := f.preimageSubfan_cones_subset S hface σ.property
    have hleast := (f.mem_preimageCones_iff S hσ).1 (by
      simpa only [Fan.subfan_cones] using σ.property)
    let υ : Ψ.cones := ⟨f.leastCone hσ, f.leastCone_mem hσ⟩
    have hmaps : Set.MapsTo f.realMap (σ.val : Set V) (υ.val : Set V') :=
      fun x hx ↦ f.map_le_leastCone hσ ⟨x, hx, rfl⟩
    refine ⟨⟨υ.val, by simpa only [Fan.subfan_cones] using hleast⟩,
      affineChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      f.affineChartι_comp_finiteFanSchemeHom R ⟨σ.val, hσ⟩ υ hmaps]
  · rintro ⟨τ, hx⟩
    obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
    have hτ : τ.val ∈ S := by simpa only [Fan.subfan_cones] using τ.property
    obtain ⟨σ', y', hy', hσ'⟩ :=
      f.exists_affineChartι_eq_of_finiteFanSchemeHom_mem R σ y ⟨τ.val, hS hτ⟩ hx
    exact ⟨⟨σ'.val, by simpa only [Fan.subfan_cones] using
      (f.mem_preimageCones_iff S σ'.property).2 (hface hτ hσ')⟩, y', hy'⟩

/-- A restriction to an open subfan is a pullback of toric schemes. -/
theorem isPullback_preimageSubfan_finiteFanSchemeHom :
    IsPullback ((preimageInclusion).finiteFanSchemeHom R)
      ((f.restrictToPreimage S hS hface).finiteFanSchemeHom R)
      (f.finiteFanSchemeHom R) ((targetInclusion).finiteFanSchemeHom R) :=
  (IsOpenImmersion.isPullback _ _ _ _ (f.preimageSubfan_finiteFanSchemeHom_comp R S hS hface)
    (TopologicalSpace.Opens.ext
      (f.range_preimageSubfanInclusion_finiteFanSchemeHom R S hS hface).symm)).flip

end FanHom

end TauCeti.Toric

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ) {σ : PointedCone ℝ V}
  (hΦ : σ ∈ Φ.cones) (hΨ : σ ∈ Ψ.cones)

/-- The morphism of a subdivision restricts to the identity on the chart of a common cone. -/
@[reassoc]
theorem affineChartι_comp_finiteFanSchemeHom :
    Φ.affineChartι R ⟨σ, hΦ⟩ ≫ h.toFanHom.finiteFanSchemeHom R =
      Ψ.affineChartι R ⟨σ, hΨ⟩ := by
  have hmaps : Set.MapsTo h.toFanHom.realMap (σ : Set V) σ := by
    rw [h.toFanHom_realMap]
    exact Set.mapsTo_id _
  rw [h.toFanHom.affineChartι_comp_finiteFanSchemeHom R ⟨σ, hΦ⟩ ⟨σ, hΨ⟩ hmaps]
  simp only [h.toFanHom_latticeMap, h.toFanHom_realMap, affineChartMap_id,
    Category.id_comp]

/-- The preimage of the chart of a common cone is the chart of that cone in the subdivision. -/
theorem preimage_range_affineChartι :
    h.toFanHom.finiteFanSchemeHom R ⁻¹' Set.range (Ψ.affineChartι R ⟨σ, hΨ⟩) =
      Set.range (Φ.affineChartι R ⟨σ, hΦ⟩) := by
  ext x
  constructor
  · intro hx
    obtain ⟨κ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
    obtain ⟨κ', y', hy', hσ'⟩ := h.toFanHom.exists_affineChartι_eq_of_finiteFanSchemeHom_mem R
      κ y ⟨σ, hΨ⟩ hx
    have hle : κ'.val ≤ σ := by
      intro z hz
      apply hσ'.le
      have hm := h.toFanHom.mapsTo_leastCone κ'.property hz
      rwa [h.toFanHom_realMap, LinearMap.id_apply] at hm
    let hface := Φ.isFaceOf_of_le hΦ κ'.property hle
    refine ⟨faceAffineChartMap R Φ.lattice hface y', ?_⟩
    rw [← Scheme.Hom.comp_apply, Φ.faceAffineChartMap_comp_affineChartι R
      (τ := κ') (σ := ⟨σ, hΦ⟩) hface, hy']
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [← Scheme.Hom.comp_apply, h.affineChartι_comp_finiteFanSchemeHom R hΦ hΨ]

/-- A common cone chart of a fan and its subdivision gives a pullback square. -/
theorem isPullback_affineChartι :
    IsPullback (Φ.affineChartι R ⟨σ, hΦ⟩) (𝟙 _) (h.toFanHom.finiteFanSchemeHom R)
      (Ψ.affineChartι R ⟨σ, hΨ⟩) := by
  apply (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
  · simpa only [Category.id_comp] using h.affineChartι_comp_finiteFanSchemeHom R hΦ hΨ
  · apply SetLike.coe_injective
    exact h.preimage_range_affineChartι R hΦ hΨ

include hΦ in
/-- The chart of a common cone lies in the isomorphism locus of the subdivision morphism. -/
theorem range_affineChartι_subset_isoLocus :
    Set.range (Ψ.affineChartι R ⟨σ, hΨ⟩) ⊆ (h.toFanHom.finiteFanSchemeHom R).isoLocus := by
  let j := Ψ.affineChartι R ⟨σ, hΨ⟩
  have hp := h.isPullback_affineChartι R hΦ hΨ
  have : IsIso (hp.isoPullback.hom ≫ Limits.pullback.snd (h.toFanHom.finiteFanSchemeHom R) j) := by
    dsimp only [j]
    rw [hp.isoPullback_hom_snd]
    infer_instance
  have hi := IsIso.of_isIso_comp_left hp.isoPullback.hom
    (Limits.pullback.snd (h.toFanHom.finiteFanSchemeHom R) j)
  rw [← Scheme.Hom.coe_opensRange]
  exact (h.toFanHom.finiteFanSchemeHom R).le_isoLocus_iff.mpr
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictOpensRange _ j) |>.mpr hi)

section LocalFans

variable (R : Type u) [CommRing R] {N : Type u} {V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- A subdivision of local fans gives a pullback square when those fans are
the target subfan and its preimage under the ambient subdivision. -/
theorem isPullback_finiteFanSchemeHom_of_localFans {A B A' B' : Fan i}
    (h : A.IsSubdivision B) (h' : A'.IsSubdivision B')
    (S : Set (PointedCone ℝ V)) (hS : S ⊆ B.cones)
    (hface : ∀ ⦃κ τ⦄, κ ∈ S → τ.IsFaceOf κ → τ ∈ S)
    (ha : A'.cones = h.toFanHom.preimageCones S) (hb : B'.cones = S)
    (a : FanHom A' A) (b : FanHom B' B)
    (ha₀ : a.latticeMap = AddMonoidHom.id N) (hb₀ : b.latticeMap = AddMonoidHom.id N) :
    IsPullback (a.finiteFanSchemeHom R) (h'.toFanHom.finiteFanSchemeHom R)
      (h.toFanHom.finiteFanSchemeHom R) (b.finiteFanSchemeHom R) := by
  have ea : h.toFanHom.preimageSubfan S hface = A' :=
    Fan.ext ((Fan.subfan_cones ..).trans ha.symm)
  have eb : B.subfan S hS hface = B' := Fan.ext ((Fan.subfan_cones ..).trans hb.symm)
  subst A'
  subst B'
  have ea' : a = A.subfanInclusion (h.toFanHom.preimageCones S)
      (h.toFanHom.preimageCones_subset S) (h.toFanHom.preimageCones_closedUnderFaces S hface) :=
    FanHom.ext (ha₀.trans (subfanInclusion_latticeMap ..).symm)
  have eb' : b = B.subfanInclusion S hS hface :=
    FanHom.ext (hb₀.trans (subfanInclusion_latticeMap ..).symm)
  have eh : h'.toFanHom = h.toFanHom.restrictToPreimage S hS hface := by
    apply FanHom.ext
    rw [IsSubdivision.toFanHom_latticeMap, FanHom.restrictToPreimage_latticeMap,
      IsSubdivision.toFanHom_latticeMap]
  rw [ea', eb', eh]
  exact h.toFanHom.isPullback_preimageSubfan_finiteFanSchemeHom R S hS hface

end LocalFans

end TauCeti.Toric.Fan.IsSubdivision
