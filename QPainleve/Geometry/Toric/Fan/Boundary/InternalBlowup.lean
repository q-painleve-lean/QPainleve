/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Ramification
public import QPainleve.AlgebraicGeometry.Modules.Differentials.Canonical
public import QPainleve.Geometry.Toric.Fan.InternalBlowup
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative

import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Basic
import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Ramification
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import QPainleve.Geometry.Toric.Fan.Boundary.Node
import QPainleve.Geometry.Toric.BaseChange.Boundary.Node.Basic

/-!
# The strict boundary of ordered internal blowups

The toric boundary remains a nodal effective Cartier divisor after blowing up an
ordered sequence of smooth centers on its strict transform. This includes
sequences with repeated centers.
-/

public section

open AlgebraicGeometry CategoryTheory Module QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable {k : Type u} [Field k] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)

local notation "S" => Spec (CommRingCat.of k)
local notation "Z" => (Φ.finiteFanScheme k)
local notation "D" => Φ.toricBoundaryIdeal k inferInstance
local notation "model[" c "]" => internalBlowupModel b s c
local notation "T[" c "]" => WithBoundary.toTower (Sigma.snd (model[c]))
local notation "B[" c "]" => Scheme.Hom.ker (WithBoundary.boundaryι (Sigma.snd (model[c])))
local notation "hT[" c "]" => isClosedPointTower_alongBoundary_internalCenter b s c
local notation "rankTwo" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)

include hΦ in
/-- If the boundary of a regular toric surface is effective Cartier, its strict
transform in an ordered internal blowup is effective Cartier. The parameters can
include repeated centers. -/
theorem isEffectiveCartier_internalBlowupModelBoundary [PerfectField k] (c : Fin r → kˣ)
    (hD : (D).IsEffectiveCartier) : (B[c]).IsEffectiveCartier := by
  let : SmoothOfRelativeDimension 2 (Z ↘ S) :=
    (finiteFanScheme_over k Φ).symm ▸
      (rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k hΦ)
  let J (j : Fin r) := (s j).internalCenter b (c j)
  have h := strictTransform_ker_comp_alongBoundary (D).subschemeι (𝟙 (D).subscheme) J
    (fun j ↦ by simpa only [comap_id] using (J j).property)
  simp only [Category.id_comp, ker_subschemeι] at h
  exact h ▸ (hT[c]).isEffectiveCartier_strictTransform (Z ↘ S) hD

include hΦ hc in
/-- The strict boundary in the ordered internal model is nodal since its
closed immersion has the original toric boundary as its domain. -/
theorem atWorstNodalOfRelativeDimensionOne_internalBlowupModelBoundary (c : Fin r → kˣ) :
    AtWorstNodalOfRelativeDimensionOne ((B[c]).subschemeι ≫ (T[c]).toBase ≫ Z ↘ S) := by
  let j := (model[c]).2.boundaryι
  have hj : j ≫ (T[c]).toBase ≫ Z ↘ S =
      (D).subschemeι ≫ Φ.finiteFanSchemeToSpec k := by
    rw [← finiteFanScheme_over k]
    exact (model[c]).2.boundaryι_toBase_assoc _
  let e := asIso j.toImage
  apply (MorphismProperty.cancel_left_of_respectsIso
    (P := @AtWorstNodalOfRelativeDimensionOne) e.hom _).mp
  have he : e.hom ≫ (B[c]).subschemeι = j := Scheme.Hom.toImage_imageι j
  rw [← Category.assoc, he, hj]
  exact Φ.atWorstNodalOfRelativeDimensionOne_toricBoundary k hΦ hc rankTwo
end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

universe u

variable (K : Type u) [Field K] [PerfectField K] {N V : Type u}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]
  (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → Kˣ)

local notation "S" => Spec (CommRingCat.of K)
local notation "D" => Φ.toricBoundaryIdeal K h₀
local notation "U" => internalBlowupModel b s c
local notation "π" => toBase (WithBoundary.toTower (Sigma.snd U))
local notation "closedTower" => isClosedPointTower_alongBoundary_internalCenter b s c
local notation "base" => Φ.finiteFanSchemeToSpec K
local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

/-- The total transform of the toric boundary is the strict boundary times the
ramification ideal of the specified ordered blowdown. The center parameters may repeat. -/
theorem comap_toricBoundaryIdeal_internalBlowupModel
    (hΦ : Φ.IsRegular) (hcart : (D).IsEffectiveCartier) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme K ↘ S) := by
      rw [finiteFanScheme_over K]
      exact rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
    (D).comap π = (U).2.boundaryι.ker *
      (isClosedPointTower_alongBoundary_internalCenter b s c).ramificationIdealSheafToBase K := by
  classical
  have : SmoothOfRelativeDimension 2 base :=
    rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
  have : Smooth base := SmoothOfRelativeDimension.smooth 2 _
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme K ↘ S) := by
    rwa [finiteFanScheme_over K]
  have : IsNoetherian (Φ.finiteFanScheme K) := isNoetherian_of_finiteType base
  let hT := isClosedPointTower_alongBoundary_internalCenter b s c
  let J (j : Fin n) := (s j).internalCenter b (c j)
  have hpoints (j : Fin n) : ∃ p : (D).subscheme, IsClosed ({p} : Set (D).subscheme) ∧
      (J j).val = ((D).subscheme.fromSpecResidueField p).ker := by
    simpa only [J, Ray.internalCenter_val] using
      (s j).exists_closedPoint_ker_binomialCenterOnBoundary rankTwo
        (b.detDualEquiv_self _) ((s j).surjective_detCharacter b) (c j)
  choose p hp hJ using hpoints
  have hreg (j : Fin n) : IsRegularLocalRing ((D).subscheme.presheaf.stalk (p j)) := by
    apply (s j).isRegularLocalRing_stalk_of_mem_support_internalCenter b (c j)
    rw [hJ, ← SetLike.mem_coe, Scheme.support_ker_fromSpecResidueField_of_isClosed (hp j)]
    exact Set.mem_singleton _
  have he (j : Fin n) : ((J j).val.comap (𝟙 (D).subscheme)).IsEffectiveCartier := by
    simpa only [comap_id] using (J j).property
  have hι : ((𝟙 (D).subscheme) ≫ (D).subschemeι).ker.IsEffectiveCartier := by
    simpa only [Category.id_comp, ker_subschemeι] using hcart
  have hreg' (j : Fin n) (q : (D).subscheme) (hq : (𝟙 (D).subscheme) q = p j) :
      IsRegularLocalRing ((D).subscheme.presheaf.stalk q) := by
    rw [Scheme.Hom.id_base, TopCat.coe_id, id_eq] at hq
    exact hq ▸ hreg j
  have hcoeff := strictTransformCoefficients_alongBoundary (D).subschemeι (𝟙 (D).subscheme) base J p
    hp hJ he hreg' hι hT
  have hstrict := strictTransform_ker_comp_alongBoundary (D).subschemeι (𝟙 (D).subscheme) J he
  simp only [Category.id_comp, ker_subschemeι] at hstrict hcoeff
  simp only [Scheme.Hom.id_base, TopCat.coe_id, Set.range_id, Set.mem_univ, ite_true] at hcoeff
  exact (hT.comap_eq_strictTransform_mul_ramification_of_coefficients_eq_neg_one
    hcart (congrFun hcoeff)).trans (congrArg (· * hT.ramificationIdealSheafToBase K) hstrict)

/-- Ordered internal blowups preserve the anticanonical boundary. The ideal of
the strict boundary represents the canonical class if the original boundary ideal does. -/
theorem canonicalClass_internalBlowupModel (hΦ : Φ.IsRegular) (hD : (D).IsEffectiveCartier)
    (hStrict : (U).2.boundaryι.ker.IsEffectiveCartier) :
    letI : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme K ↘ S) := by
      rw [finiteFanScheme_over K]
      exact rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
    letI : (U).1.Over S := ⟨π ≫ (Φ.finiteFanScheme K ↘ S)⟩
    letI : SmoothOfRelativeDimension 2 ((U).1 ↘ S) :=
      (closedTower).smoothOfRelativeDimension (Φ.finiteFanScheme K ↘ S)
    LineBundleClass.mk hD.toInvertibleSheaf =
        LineBundleClass.mk (QPainleve.canonicalBundle K (Φ.finiteFanScheme K) 2) →
      LineBundleClass.mk hStrict.toInvertibleSheaf =
        LineBundleClass.mk (QPainleve.canonicalBundle K (U).1 2) := by
  intro hK
  have : SmoothOfRelativeDimension 2 (Φ.finiteFanScheme K ↘ S) := by
    rw [finiteFanScheme_over K]
    exact rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec K hΦ
  let : (U).1.Over S := ⟨π ≫ (Φ.finiteFanScheme K ↘ S)⟩
  let : SmoothOfRelativeDimension 2 ((U).1 ↘ S) :=
    (closedTower).smoothOfRelativeDimension (Φ.finiteFanScheme K ↘ S)
  let : (π).IsOver S := ⟨rfl⟩
  let : Smooth (Φ.finiteFanScheme K ↘ S) := SmoothOfRelativeDimension.smooth 2 _
  let : IsNoetherian (Φ.finiteFanScheme K) := isNoetherian_of_finiteType
    (Φ.finiteFanScheme K ↘ S)
  let hRam := (closedTower).isEffectiveCartier_ramificationIdealSheafToBase K
  let hTot := (closedTower).isEffectiveCartier_totalTransform (Φ.finiteFanScheme K ↘ S) hD
  have hI := comap_toricBoundaryIdeal_internalBlowupModel K b s c hΦ hD
  have hPic : LineBundleClass.pullback π (LineBundleClass.mk hD.toInvertibleSheaf) =
      LineBundleClass.mk hStrict.toInvertibleSheaf * LineBundleClass.mk hRam.toInvertibleSheaf := by
    rw [hD.pullback_mk_toInvertibleSheaf hTot,
      LineBundleClass.mk_toInvertibleSheaf_congr hTot
        (TauCeti.isEffectiveCartier_mul hStrict hRam) hI,
      LineBundleClass.mk_toInvertibleSheaf_mul]
  have hR := (closedTower).ramificationIdealSheafToBase_def K
  have hK' := QPainleve.mk_canonicalBundle_eq_pullback_mul_inv_ramification K π 2 (hR ▸ hRam)
  rw [← LineBundleClass.mk_toInvertibleSheaf_congr hRam _ hR, ← hK, hPic,
    mul_inv_cancel_right] at hK'
  exact hK'.symm

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  (b : Basis (Fin 2) ℤ N) {r : ℕ} (s : Fin r → Φ.Ray) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z" => Φ.algebraicRealization
local notation "D" => Φ.boundaryIdeal inferInstance
local notation "model[" c "]" => internalBlowupTower b s c
local notation "T[" c "]" => WithBoundary.toTower (Sigma.snd (model[c]))
local notation "B[" c "]" => Scheme.Hom.ker (WithBoundary.boundaryι (Sigma.snd (model[c])))
local notation "rankTwo" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)

include hΦ in
/-- If the boundary of a regular toric surface is effective Cartier, its strict
transform in an ordered internal blowup is effective Cartier. The parameters can
include repeated centers. -/
theorem isEffectiveCartier_internalBlowupBoundary (c : Fin r → ℂˣ)
    (hD : (D).IsEffectiveCartier) : (B[c]).IsEffectiveCartier := by
  have hD₀ : (Φ.toricBoundaryIdeal ℂ inferInstance).IsEffectiveCartier := by
    rw [← Φ.comap_boundaryIdeal_finiteFanSchemeComplexIso]
    exact hD.comap Φ.finiteFanSchemeComplexIso.hom
  obtain ⟨e, he⟩ := exists_internalBlowupModel_iso_internalBlowupTower b s c
  have h := isEffectiveCartier_internalBlowupModelBoundary b s hΦ c hD₀
  rw [← he] at h
  simpa only [← comap_comp, Iso.inv_hom_id, comap_id] using h.comap e.inv


include hΦ hc in
/-- The strict boundary in the ordered internal model is nodal since its
closed immersion has the original toric boundary as its domain. -/
theorem atWorstNodalOfRelativeDimensionOne_internalBlowupBoundary (c : Fin r → ℂˣ) :
    AtWorstNodalOfRelativeDimensionOne ((B[c]).subschemeι ≫ (T[c]).toBase ≫ Z ↘ S) := by
  let j := (model[c]).2.boundaryι
  have hj : j ≫ (T[c]).toBase ≫ Z ↘ S =
      (D).subschemeι ≫ Φ.algebraicRealizationStructureMap := by
    rw [← algebraicRealization_over]
    exact (model[c]).2.boundaryι_toBase_assoc _
  let e := asIso j.toImage
  apply (MorphismProperty.cancel_left_of_respectsIso
    (P := @AtWorstNodalOfRelativeDimensionOne) e.hom _).mp
  have he : e.hom ≫ (B[c]).subschemeι = j := Scheme.Hom.toImage_imageι j
  rw [← Category.assoc, he, hj]
  exact Φ.atWorstNodalOfRelativeDimensionOne_boundaryIdeal hΦ hc rankTwo

end TauCeti.Toric.Fan
