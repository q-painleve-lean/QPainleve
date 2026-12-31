/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Fan.StarSubdivision.Affine
public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import QPainleve.AlgebraicGeometry.Blowup.Affine
import QPainleve.AlgebraicGeometry.Blowup.Point.Fiber
import QPainleve.AlgebraicGeometry.Blowup.Pullback
import QPainleve.AlgebraicGeometry.Morphisms.IsIso
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan
import QPainleve.Geometry.Toric.Algebraic.Surface.TwoDimensional
import QPainleve.Geometry.Toric.Algebraic.BaseChange.FiniteType
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Star subdivisions and blowups of distinguished sections

The affine blowup comparison for a two-dimensional cone extends to the entire regular
surface fan. The preimage of the cone chart is its affine star subdivision, and on
the other cone charts the subdivision morphism is an isomorphism. Over a field the
center is the distinguished point of the chosen cone.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [CommRing k] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

variable {Φ} (hΦ : Φ.IsRegular) (σ : Φ.cones)
  (hN : Module.finrank ℤ N = 2) (hc : Nat.card (ToricRay σ.val) = 2)

include hΦ hN hc in
private theorem preimageCones_starSubdivisionAlong_faces :
    let hσ := isRegular_iff.1 hΦ _ σ.property
    let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ.val) hσ.fg
    let hsub := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property
      (ne_bot_of_card_toricRay_eq_two hc)
    hsub.toFanHom.preimageCones {τ | τ.IsFaceOf σ.val} =
      (Fan.starSubdivision Φ.lattice A hσ).cones := by
  dsimp only
  let hσ := isRegular_iff.1 hΦ _ σ.property
  let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ.val) hσ.fg
  let h := Φ.starSubdivisionAlong_isSubdivision hΦ σ.property (ne_bot_of_card_toricRay_eq_two hc)
  ext κ
  constructor
  · intro hκ
    have hκ' := h.toFanHom.preimageCones_subset _ hκ
    have hle := (h.le_leastCone hκ').trans ((h.toFanHom.mem_preimageCones_iff _ hκ').1 hκ).le
    rcases (Φ.mem_starSubdivisionAlong_cones hΦ σ.property).1 hκ' with
      ⟨hκΦ, hσκ⟩ | ⟨τ, hτ, hστ, hκτ⟩
    · exact mem_starSubdivision_cones_of_isFaceOf Φ.lattice A hσ
        (Φ.isFaceOf_of_le σ.property hκΦ hle)
        (ToricRay.exists_mem_faceFinset_not_le_of_not_le _ _ hσ.toIsToricCone.salient hσκ)
    · have he : σ.val = τ :=
        congrArg Subtype.val (eq_of_le_fullCone hΦ hN hc (τ := ⟨τ, hτ⟩) hστ)
      subst τ
      exact hκτ
  · intro hκ
    have hκ' := (Φ.mem_starSubdivisionAlong_cones hΦ σ.property).2
      (Or.inr ⟨σ.val, σ.property, le_rfl, hκ⟩)
    refine (h.toFanHom.mem_preimageCones_iff {τ | τ.IsFaceOf σ.val} hκ').2
      (Φ.isFaceOf_of_le σ.property (h.toFanHom.leastCone_mem hκ') ?_)
    apply h.toFanHom.leastCone_le hκ' σ.property
    rw [IsSubdivision.toFanHom_realMap, PointedCone.map_id]
    exact le_of_mem_starSubdivision_cones _ _ _ hκ

section LocalComparison

variable (h₀ : σ.val ≠ ⊥)

local notation "Ψ" => Φ.starSubdivisionAlong hΦ σ.property
local notation "F" => (Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀)
local notation "π" => FanHom.finiteFanSchemeHom k (IsSubdivision.toFanHom F)
local notation "I" => Scheme.Hom.ker (Φ.distinguishedSection (R := k) σ)
local notation "J" => RingHom.ker
  (AlgHom.toRingHom (facePointAlgebraHom Φ.lattice (⊤ : σ.val.Face) k))

include hΦ hN hc in
private theorem exists_isPullback_starSubdivisionAlong_rees :
    ∃ j : Proj (reesAlgebra.grade J) ⟶ (Fan.finiteFanScheme k Ψ),
      IsPullback j (Proj.toSpecCoeff (reesAlgebra.grade J)) π (Φ.affineChartι k σ) := by
  let hσ := isRegular_iff.1 hΦ _ σ.property
  let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ.val) hσ.fg
  let P := Fan.starSubdivision Φ.lattice A hσ
  let Q := Fan.ofCone Φ.lattice hσ.toIsToricCone
  obtain ⟨hA, e, he⟩ := exists_iso_reesBlowup_starSubdivision Φ.lattice k hσ hN hc
  let q : Q.cones := ⟨σ.val, (Fan.mem_ofCone_cones _ _).2 (.refl _)⟩
  let a : FanHom P Ψ := FanHom.ofLatticeMap _ _ (AddMonoidHom.id N) fun κ hκ ↦ by
    rw [IsIntegralLattice.extend_id, PointedCone.map_id]
    exact ⟨κ, (Φ.mem_starSubdivisionAlong_cones hΦ σ.property).2
      (Or.inr ⟨σ.val, σ.property, le_rfl, hκ⟩), le_rfl⟩
  let S : Set (PointedCone ℝ V) := {τ | τ.IsFaceOf σ.val}
  let hS := Φ.isFaceOf_subset_cones σ.property
  let hface : ∀ ⦃κ τ⦄, κ ∈ S → τ.IsFaceOf κ → τ ∈ S := fun _ _ hκ hτ ↦ hτ.trans hκ
  let Q' := Φ.subfan S hS hface
  let b' := Φ.subfanInclusion S hS hface
  have hQ : Q = Q' := Φ.ofCone_eq_subfan σ.property
  let b : FanHom Q Φ := hQ.symm ▸ b'
  have hb (B : Fan i) (hB : B = Q') (hσB : σ.val ∈ B.cones) :
      let bB : FanHom B Φ := hB.symm ▸ b'
      bB.latticeMap = AddMonoidHom.id N ∧
        B.affineChartι k ⟨σ.val, hσB⟩ ≫ bB.finiteFanSchemeHom k =
          Φ.affineChartι k σ := by
    subst B
    exact ⟨Φ.subfanInclusion_latticeMap S hS hface,
      Φ.affineChartι_comp_subfanInclusion_finiteFanSchemeHom k S hS hface _⟩
  obtain ⟨hb₀, hbσ⟩ := hb Q hQ q.property
  have hp := IsSubdivision.isPullback_finiteFanSchemeHom_of_localFans k F
    (Fan.starSubdivision_isSubdivision Φ.lattice A hσ hA) S hS hface
    (preimageCones_starSubdivisionAlong_faces hΦ σ hN hc).symm
    (show Q.cones = S by rw [hQ, subfan_cones]) a b
    (FanHom.ofLatticeMap_latticeMap ..) hb₀
  have he' : e.hom ≫ Proj.toSpecCoeff (reesAlgebra.grade J) ≫ Q.affineChartι k q =
      (Fan.starSubdivision_isSubdivision Φ.lattice A hσ hA).toFanHom.finiteFanSchemeHom k := by
    simpa only [toSpecCoeff_reesAlgebra, Category.assoc] using he
  have hq : IsIso (Q.affineChartι k q) := isIso_affineChartι_ofCone k _ _
  refine ⟨e.inv ≫ a.finiteFanSchemeHom k, hp.of_iso e (Iso.refl _) (asIso (Q.affineChartι k q)).symm
    (Iso.refl _) (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]) ?_
    (by simp) ?_⟩
  · apply (cancel_mono (Q.affineChartι k q)).mp
    simpa only [Category.assoc, Iso.symm_hom, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
      using he'.symm
  · apply (cancel_epi (Q.affineChartι k q)).mp
    simpa only [Category.comp_id, Iso.refl_hom, Category.assoc, Iso.symm_hom, asIso_inv,
      IsIso.hom_inv_id_assoc] using hbσ

include hΦ hN hc in
private theorem exists_starSubdivisionAlong_localComparison (τ : Φ.cones) :
    ∃ (W : Scheme) (a : W ⟶ Fan.finiteFanScheme k Ψ) (b : W ⟶ (I).blowup)
      (q : W ⟶ affineChart k Φ.lattice τ.val), IsPullback a q π (Φ.affineChartι k τ) ∧
        IsPullback b q (I).blowupToBase (Φ.affineChartι k τ) := by
  by_cases ht : σ = τ
  · subst τ
    obtain ⟨a, ha⟩ := exists_isPullback_starSubdivisionAlong_rees k hΦ σ hN hc h₀
    obtain ⟨b, hb⟩ := (I).exists_isPullback_toSpecCoeff_reesAlgebra
      (Φ.affineChartι k σ) (J) (Φ.comap_ker_distinguishedSection (R := k) σ)
    exact ⟨_, a, b, _, ha, hb⟩
  · have hστ : ¬ σ ≤ τ := fun h ↦ ht (eq_of_le_fullCone hΦ hN hc h)
    have hτ := Φ.mem_starSubdivisionAlong_cones_of_not_le hΦ σ.property τ.property hστ
    let j := Φ.affineChartι k τ
    have : IsOpenImmersion j := Fan.isOpenImmersion_affineChartι k τ
    have hj : ((I).comap j).IsEffectiveCartier :=
      (Φ.comap_ker_distinguishedSection_otherChart (R := k) σ τ hστ).symm ▸ isEffectiveCartier_top _
    exact ⟨_, _, (I).blowupLift j hj, 𝟙 _, (F).isPullback_affineChartι k hτ τ.property,
      ((I).isPullback_blowupLift j hj).flip⟩

include hΦ hN hc in
/-- The star subdivision of a regular rank-two fan at a two-dimensional cone is
isomorphic to the blowup at the distinguished section of that cone over
the original toric scheme. On the zero-cone chart the projection equation identifies
the comparison with the canonical lift by uniqueness of the blowup lift. -/
theorem exists_iso_blowup_starSubdivisionAlong :
    ∃ (h₀ : σ.val ≠ ⊥)
      (e : (Φ.starSubdivisionAlong hΦ σ.property).finiteFanScheme k ≅
        (Φ.distinguishedSection (R := k) σ).ker.blowup),
      e.hom ≫ (Φ.distinguishedSection (R := k) σ).ker.blowupToBase =
        (Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀).toFanHom.finiteFanSchemeHom k := by
  let h₀ := ne_bot_of_card_toricRay_eq_two hc
  let f := (Φ.starSubdivisionAlong_isSubdivision hΦ σ.property h₀).toFanHom.finiteFanSchemeHom k
  choose W a b q ha hb using exists_starSubdivisionAlong_localComparison k hΦ σ hN hc h₀
  let cover {Z : Scheme} (p : Z ⟶ Φ.finiteFanScheme k) (j : ∀ τ, W τ ⟶ Z)
      (h : ∀ τ, IsPullback (j τ) (q τ) p (Φ.affineChartι k τ)) : Z.OpenCover :=
    ⟨⟨Φ.cones, W, j⟩, Precoverage.mem_coverings_of_isPullback _
      (Φ.affineChartOpenCover k).mem₀ p j q h⟩
  let 𝒱 := cover f a ha
  let 𝒰 := cover (I).blowupToBase b hb
  have hcartier : ((I).comap f).IsEffectiveCartier := by
    refine isEffectiveCartier_of_forall_exists_isOpenImmersion _ fun z ↦ ?_
    obtain ⟨τ, y, hy⟩ := 𝒱.exists_eq z
    refine ⟨W τ, a τ, 𝒱.map_prop τ, ⟨y, hy⟩, ?_⟩
    rw [← comap_comp, (ha τ).w, ← (hb τ).w, comap_comp]
    let : IsOpenImmersion (b τ) := 𝒰.map_prop τ
    exact (I).isEffectiveCartier_comap_blowupToBase.comap _
  let g := (I).blowupLift f hcartier
  have hg : g ≫ (I).blowupToBase = f := (I).blowupLift_blowupToBase _ _
  have hlocal (τ) : a τ ≫ g = b τ := by
    let : IsOpenImmersion (a τ) := 𝒱.map_prop τ
    apply (I).blowup_hom_ext
    · rw [Category.assoc, hg, (ha τ).w, (hb τ).w]
    · rw [Category.assoc, hg, comap_comp]
      exact hcartier.comap _
  have : IsIso g := 𝒰.isIso_of_isPullback fun τ ↦ by
    refine ⟨W τ, a τ, 𝟙 (W τ), ?_, (Iso.refl (W τ)).isIso_hom⟩
    change IsPullback (a τ) (𝟙 (W τ)) g (b τ)
    exact IsPullback.of_bot (by simpa only [Category.id_comp, hg] using ha τ)
      (by simpa only [Category.id_comp] using hlocal τ) (hb τ)
  exact ⟨h₀, asIso g, hg⟩

end LocalComparison

section ClosedPoint

variable (k : Type u) [Field k] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

local notation "pt" => IsLocalRing.closedPoint k

/-- The blowup at the distinguished point of a regular toric surface has that point as center. -/
theorem centre_eq_singleton_distinguishedSection_of_blowup
    (hΦ : Φ.IsRegular) (hN : Module.finrank ℤ N = 2) (σ : Φ.cones)
    {Y : Scheme.{u}} (f : Y ⟶ Φ.finiteFanScheme k)
    (w : Y ≅ (Φ.distinguishedSection (R := k) σ).ker.blowup)
    (hw : w.hom ≫ (Φ.distinguishedSection (R := k) σ).ker.blowupToBase = f) :
    f.centre = {Φ.distinguishedSection (R := k) σ pt} := by
  let s := Φ.finiteFanSchemeToSpec k
  let : SmoothOfRelativeDimension 2 s :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  exact Scheme.Hom.centre_eq_singleton_of_blowup_at_rational_point s
    (Φ.distinguishedSection (R := k) σ) w hw

/-- The blowup at the distinguished point fails to be an isomorphism at that point. -/
theorem notMem_isoLocus_distinguishedSection_of_blowup
    (hΦ : Φ.IsRegular) (hN : Module.finrank ℤ N = 2) (σ : Φ.cones)
    {Y : Scheme.{u}} (f : Y ⟶ Φ.finiteFanScheme k)
    (w : Y ≅ (Φ.distinguishedSection (R := k) σ).ker.blowup)
    (hw : w.hom ≫ (Φ.distinguishedSection (R := k) σ).ker.blowupToBase = f) :
    Φ.distinguishedSection (R := k) σ pt ∉ f.isoLocus := by
  have hcentre := Φ.centre_eq_singleton_distinguishedSection_of_blowup k hΦ hN σ f w hw
  have hmem : Φ.distinguishedSection (R := k) σ pt ∈ f.centre := by
    rw [hcentre]
    exact Set.mem_singleton _
  simpa only [Scheme.Hom.centre_def, Set.mem_compl_iff, SetLike.mem_coe] using hmem

end ClosedPoint

end TauCeti.Toric.Fan
