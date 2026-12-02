/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Mutation.Complement
public import QPainleve.Geometry.Toric.Fan.Ruling.Centers
public import QPainleve.Geometry.Toric.Fan.Boundary.Ideal
public import QPainleve.Geometry.Toric.Fan.Boundary.InternalCenter
public import TauCeti.AlgebraicGeometry.Blowup.Pullback

import QPainleve.Algebra.Polynomial.Laurent
import QPainleve.AlgebraicGeometry.Blowup.Projective.Divisors
import QPainleve.AlgebraicGeometry.Blowup.Projective.Sections
import QPainleve.AlgebraicGeometry.Blowup.StrictTransform.Reduced
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.Restriction
import QPainleve.Geometry.Toric.Fan.Ruling.Boundary
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Fan.Separated
import QPainleve.LinearAlgebra.Dual.Basis
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Toric mutation at the pivot fiber

The opposite-ray center blowups over the base torus of the pivot ruling are identified
by the projective-line elementary transformation. In torus coordinates this map is the
binomial twist of Gross, Hacking and Keel, [*Birational geometry of cluster algebras*][GHK],
§3.1.

[GHK]: https://arxiv.org/html/1309.2573v2#S3.SS1
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Module Multiplicative PointedCone
open AddMonoidAlgebra LaurentPolynomial
open TauCeti.AlgebraicGeometry (projectiveLine)

namespace TauCeti.Toric.Fan

variable {K : Type} [Field K] {N V : Type} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {Φ : Fan i} (b : Basis (Fin 2) ℤ N) (ρ : Φ.Ray)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : Kˣ)

local notation "v" => ρ.primitiveGenerator
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "m" => LinearMap.toAddMonoidHom (Basis.detDualEquiv b v)
local notation "h₀" => detCharacter_nonneg_or_nonpos Φ b hv hp hOpp
local notation "h₁" => mutationDetCharacter_nonneg_or_nonpos Φ b hv hp hOpp
local notation "L" => LaurentPolynomial K
local notation "f" => (1 + C (c : K) * T 1 : L)

private theorem pivotBinomial_ne_zero : f ≠ 0 := by
  intro he
  have hc := congrArg (fun p : L ↦ p.coeff 0) he
  simp [← LaurentPolynomial.single_eq_C_mul_T] at hc

private theorem pivot_ray_mem_mutationFan :
    hull ℝ {i v} ∈ (Ψ).cones := by
  simpa [← b.detDualEquiv_apply, b.detDualEquiv_self] using
    (Φ.hull_singleton_mem_mutationFan_iff b hv hp hOpp v).mpr hp

local notation "ρ'" => mutationFanCenterRays Φ b (fun _ : Unit ↦ ρ) () hOpp ()

private theorem opposite_ray_mem_mutationFan :
    hull ℝ {i (-v)} ∈ (Ψ).cones := by
  simpa only [mutationFanCenterRays_primitiveGenerator_self] using
    (ρ').hull_primitiveGenerator_mem

local notation "π₀" => pullback.fst (Φ.characterRuling K m h₀) (projectiveLineTorusι K)
local notation "π₁" => pullback.fst (characterRuling K Ψ m h₁) (projectiveLineTorusι K)
local notation "e[" F "]" => Fan.finiteFanSchemeComplexIso F
local notation "r[" F "," u "," h "]" =>
  (CategoryTheory.CategoryStruct.comp (Iso.inv e[F]) (Fan.characterRuling ℂ F u h))
local notation "jT" => projectiveLineTorusι ℂ
local notation "hdim" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)

private theorem pivotCharacter_apply_opposite :
    m (ρ').primitiveGenerator = 0 := by
  simp only [mutationFanCenterRays_primitiveGenerator_self, LinearMap.toAddMonoidHom_coe,
    map_neg, b.detDualEquiv_self, neg_zero]

/-- The binomial center ideal on the original pivot ray in the whole toric surface. -/
def Ray.mutationSourceCenterIdeal : (Φ.finiteFanScheme K).IdealSheafData :=
  (ρ.binomialCenter hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c).ker

/-- The global source center is the kernel of the pivot's binomial point. -/
theorem Ray.mutationSourceCenterIdeal_eq :
    ρ.mutationSourceCenterIdeal b c =
      (ρ.binomialCenter hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c).ker :=
  (rfl)

/-- The center ideal on the opposite ray of the mutated fan, using the original ruling
character. -/
def Ray.mutationTargetCenterIdeal : ((Ψ).finiteFanScheme K).IdealSheafData :=
  ((ρ').binomialCenter hdim (pivotCharacter_apply_opposite b ρ hOpp)
    (ρ.surjective_detCharacter b) c).ker

/-- The original pivot center ideal restricted to the ruling over the base torus. -/
def Ray.mutationPivotSourceIdeal :
    (pullback (Φ.characterRuling K m h₀) (projectiveLineTorusι K)).IdealSheafData :=
  (ρ.mutationSourceCenterIdeal b c).comap π₀

/-- The opposite pivot center ideal restricted to the mutated ruling over the base torus. -/
def Ray.mutationPivotTargetIdeal :
    (pullback ((Ψ).characterRuling K m h₁) (projectiveLineTorusι K)).IdealSheafData :=
  (ρ.mutationTargetCenterIdeal b hOpp c).comap π₁

/-- The source ideal is the pullback of the binomial center in its ray's determinant
character. -/
theorem Ray.mutationPivotSourceIdeal_def :
    ρ.mutationPivotSourceIdeal b hOpp c =
      (ρ.binomialCenter hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c).ker.comap
        (π₀) := (rfl)

/-- In the opposite ray's own determinant character the transformed center has parameter
`c⁻¹`. -/
theorem Ray.mutationTargetCenterIdeal_eq :
    ρ.mutationTargetCenterIdeal b hOpp c =
      ((ρ').binomialCenter hdim (b.detDualEquiv_self (ρ').primitiveGenerator)
        ((ρ').surjective_detCharacter b) c⁻¹).ker := by
  have hm : (b.detDualEquiv (ρ').primitiveGenerator).toAddMonoidHom = -m := by
    simp only [mutationFanCenterRays_primitiveGenerator_self, map_neg]
    rfl
  unfold mutationTargetCenterIdeal
  rw [← (ρ').binomialCenter_neg_inv hdim (pivotCharacter_apply_opposite b ρ hOpp)
    (ρ.surjective_detCharacter b) c]
  congr
  exact hm.symm

/-- The restricted target center is the pullback of the opposite ray's binomial ideal
with parameter `c⁻¹`. -/
theorem Ray.mutationPivotTargetIdeal_def :
    ρ.mutationPivotTargetIdeal b hOpp c =
      ((ρ').binomialCenter hdim (b.detDualEquiv_self (ρ').primitiveGenerator)
        ((ρ').surjective_detCharacter b) c⁻¹).ker.comap (π₁) := by
  rw [mutationPivotTargetIdeal, mutationTargetCenterIdeal_eq]

section Boundary

open AlgebraicGeometry.Scheme.IdealSheafData

local notation "hΦ" => Nonempty.intro (Ray.toCone Φ ρ)
local notation "hΨ" => Nonempty.intro (Φ.mutationFanConeEquiv b hv hp hOpp (Subtype.mk _ hp))
local notation "D₀" => Φ.toricBoundaryIdeal K hΦ
local notation "D₁" => toricBoundaryIdeal K (Ψ) hΨ
local notation "I₀" => Ray.mutationSourceCenterIdeal b ρ c
local notation "I₁" => Ray.mutationTargetCenterIdeal b ρ hOpp c

/-- The fixed toric boundary lifts to its strict transform in the source pivot blowup. -/
def Ray.mutationSourceBoundaryι : (D₀).subscheme ⟶ (I₀).blowup :=
  (I₀).blowupLift (D₀).subschemeι (by
    let : Nonempty Φ.cones := hΦ
    rw [ρ.mutationSourceCenterIdeal_eq b c, ← ρ.map_internalCenter_subschemeι b c,
      comap_map_of_isClosedImmersion]
    exact (ρ.internalCenter b c).property)

/-- The fixed toric boundary lifts to its strict transform in the target pivot blowup. -/
def Ray.mutationTargetBoundaryι : (D₁).subscheme ⟶ (I₁).blowup :=
  (I₁).blowupLift (D₁).subschemeι (by
    let : Nonempty (Ψ).cones := hΨ
    rw [ρ.mutationTargetCenterIdeal_eq b hOpp c,
      ← (ρ').map_internalCenter_subschemeι b c⁻¹,
      comap_map_of_isClosedImmersion]
    exact ((ρ').internalCenter b c⁻¹).property)

instance Ray.isClosedImmersion_mutationSourceBoundaryι :
    IsClosedImmersion (ρ.mutationSourceBoundaryι b c) := by
  rw [Ray.mutationSourceBoundaryι]
  exact (I₀).isClosedImmersion_blowupLift _ _

instance Ray.isClosedImmersion_mutationTargetBoundaryι :
    IsClosedImmersion (ρ.mutationTargetBoundaryι b hOpp c) := by
  rw [Ray.mutationTargetBoundaryι]
  exact (I₁).isClosedImmersion_blowupLift _ _

/-- The lifted source boundary projects to the original toric boundary. -/
@[reassoc (attr := simp)]
theorem Ray.mutationSourceBoundaryι_blowupToBase :
    ρ.mutationSourceBoundaryι b c ≫ (I₀).blowupToBase = (D₀).subschemeι := by
  rw [Ray.mutationSourceBoundaryι, blowupLift_blowupToBase]

/-- The lifted target boundary projects to the mutated toric boundary. -/
@[reassoc (attr := simp)]
theorem Ray.mutationTargetBoundaryι_blowupToBase :
    ρ.mutationTargetBoundaryι b hOpp c ≫ (I₁).blowupToBase = (D₁).subschemeι := by
  rw [Ray.mutationTargetBoundaryι, blowupLift_blowupToBase]

/-- The source embedding has the ideal of the strict transform of the toric boundary. -/
@[simp]
theorem Ray.ker_mutationSourceBoundaryι :
    (ρ.mutationSourceBoundaryι b c).ker = ((I₀).blowupMap (D₀).subschemeι).ker := by
  rw [Ray.mutationSourceBoundaryι, ker_blowupLift, ker_blowupMap]

/-- The target embedding has the ideal of the strict transform of the toric boundary. -/
@[simp]
theorem Ray.ker_mutationTargetBoundaryι :
    (ρ.mutationTargetBoundaryι b hOpp c).ker = ((I₁).blowupMap (D₁).subschemeι).ker := by
  rw [Ray.mutationTargetBoundaryι, ker_blowupLift, ker_blowupMap]

end Boundary

local notation "I₀" => Ray.mutationPivotSourceIdeal b ρ hOpp c
local notation "I₁" => Ray.mutationPivotTargetIdeal b ρ hOpp c

/-- The open inclusion of the source blowup over the base torus into the global blowup. -/
def Ray.mutationPivotSourceBlowupι : (I₀).blowup ⟶ (ρ.mutationSourceCenterIdeal b c).blowup :=
  (ρ.mutationSourceCenterIdeal b c).blowupMap π₀

/-- The open inclusion of the target blowup over the base torus into the global blowup. -/
def Ray.mutationPivotTargetBlowupι :
    (I₁).blowup ⟶ (ρ.mutationTargetCenterIdeal b hOpp c).blowup :=
  (ρ.mutationTargetCenterIdeal b hOpp c).blowupMap π₁

/-- The source pivot blowup is the restriction along the ruling's inverse image of the torus. -/
theorem Ray.isPullback_mutationPivotSourceBlowupι :
    IsPullback (I₀).blowupToBase (ρ.mutationPivotSourceBlowupι b hOpp c) π₀
      (ρ.mutationSourceCenterIdeal b c).blowupToBase :=
  (ρ.mutationSourceCenterIdeal b c).isPullback_blowupMap_of_flat π₀

/-- The target pivot blowup is the restriction along the ruling's inverse image of the torus. -/
theorem Ray.isPullback_mutationPivotTargetBlowupι :
    IsPullback (I₁).blowupToBase (ρ.mutationPivotTargetBlowupι b hOpp c) π₁
      (ρ.mutationTargetCenterIdeal b hOpp c).blowupToBase :=
  (ρ.mutationTargetCenterIdeal b hOpp c).isPullback_blowupMap_of_flat π₁

instance Ray.isOpenImmersion_mutationPivotSourceBlowupι :
    IsOpenImmersion (ρ.mutationPivotSourceBlowupι b hOpp c) :=
  MorphismProperty.of_isPullback (ρ.isPullback_mutationPivotSourceBlowupι b hOpp c)
    (inferInstanceAs (IsOpenImmersion (π₀)))

instance Ray.isOpenImmersion_mutationPivotTargetBlowupι :
    IsOpenImmersion (ρ.mutationPivotTargetBlowupι b hOpp c) :=
  MorphismProperty.of_isPullback (ρ.isPullback_mutationPivotTargetBlowupι b hOpp c)
    (inferInstanceAs (IsOpenImmersion (π₁)))

/-- The source chart inclusion commutes with the blowup projections. -/
@[reassoc (attr := simp)]
theorem Ray.mutationPivotSourceBlowupι_blowupToBase :
    ρ.mutationPivotSourceBlowupι b hOpp c ≫ (ρ.mutationSourceCenterIdeal b c).blowupToBase =
      (I₀).blowupToBase ≫ π₀ :=
  (ρ.isPullback_mutationPivotSourceBlowupι b hOpp c).w.symm

/-- The target chart inclusion commutes with the blowup projections. -/
@[reassoc (attr := simp)]
theorem Ray.mutationPivotTargetBlowupι_blowupToBase :
    ρ.mutationPivotTargetBlowupι b hOpp c ≫ (ρ.mutationTargetCenterIdeal b hOpp c).blowupToBase =
      (I₁).blowupToBase ≫ π₁ :=
  (ρ.isPullback_mutationPivotTargetBlowupι b hOpp c).w.symm

/-- Restricting the source blowup to the ruling torus preserves its exceptional ideal. -/
@[simp]
theorem Ray.comap_exceptionalIdeal_mutationPivotSourceBlowupι :
    ((ρ.mutationSourceCenterIdeal b c).comap
      (ρ.mutationSourceCenterIdeal b c).blowupToBase).comap
      (ρ.mutationPivotSourceBlowupι b hOpp c) = (I₀).comap (I₀).blowupToBase :=
  (ρ.mutationSourceCenterIdeal b c).comap_comap_blowupMap (π₀)

/-- Restricting the target blowup to the ruling torus preserves its exceptional ideal. -/
@[simp]
theorem Ray.comap_exceptionalIdeal_mutationPivotTargetBlowupι :
    ((ρ.mutationTargetCenterIdeal b hOpp c).comap
      (ρ.mutationTargetCenterIdeal b hOpp c).blowupToBase).comap
      (ρ.mutationPivotTargetBlowupι b hOpp c) = (I₁).comap (I₁).blowupToBase :=
  (ρ.mutationTargetCenterIdeal b hOpp c).comap_comap_blowupMap (π₁)

private theorem exists_pivotBasis : ∃ d : Basis (Fin 2) ℤ N,
    d 0 = v ∧ m = (d.coord 1).toAddMonoidHom :=
  b.exists_basis_zero_eq_coord_one_eq ρ.isPrimitiveGenerator.isPrimitive
    (b.detDualEquiv_self v) (ρ.surjective_detCharacter b)

local notation "d" => Classical.choose (exists_pivotBasis b ρ)

private theorem pivotBasis_zero : d 0 = v :=
  (Classical.choose_spec (exists_pivotBasis b ρ)).1

private theorem pivotBasis_coord_one : m = (Basis.coord d 1).toAddMonoidHom :=
  (Classical.choose_spec (exists_pivotBasis b ρ)).2

private theorem pivotBasis_pos {F : Fan i} (hF : hull ℝ {i v} ∈ F.cones) :
    hull ℝ {i (d 0)} ∈ F.cones := by rw [pivotBasis_zero]; exact hF

private theorem pivotBasis_neg {F : Fan i} (hF : hull ℝ {i (-v)} ∈ F.cones) :
    hull ℝ {-i (d 0)} ∈ F.cones := by rw [pivotBasis_zero, ← map_neg]; exact hF

local notation "J(" j ")" => projectiveLine.coordinateSectionCenter f j

local notation "ep₀" => pivotBasis_pos b ρ hp
local notation "en₀" => pivotBasis_neg b ρ hOpp
local notation "ep₁" => pivotBasis_pos b ρ (pivot_ray_mem_mutationFan b ρ hOpp)
local notation "en₁" => pivotBasis_neg b ρ (opposite_ray_mem_mutationFan b ρ hOpp)

open Scheme.IdealSheafData

/-- The comparison of fan schemes identifies the two pullbacks over the ruling torus. -/
theorem isPullback_characterRulingTorus_complexComparison (F : Fan i) (u : N →+ ℤ)
    (h : ∀ σ : F.cones, (∀ x ∈ σ.val, 0 ≤ F.lattice.realCharacter u x) ∨
      ∀ x ∈ σ.val, F.lattice.realCharacter u x ≤ 0) :
    IsPullback (pullback.fst (r[F,u,h]) jT ≫ Iso.inv e[F]) (pullback.snd (r[F,u,h]) jT)
      (F.characterRuling ℂ u h) jT :=
  (IsPullback.of_hasPullback (r[F,u,h]) jT).of_iso
    (Iso.refl _) (Iso.symm e[F]) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

local notation "eT[" F "," h "]" =>
  IsPullback.isoPullback (isPullback_characterRulingTorus_complexComparison F m h)

private theorem comap_comparedRulingTorus {F : Fan i}
    (h : ∀ σ : F.cones, (∀ x ∈ σ.val, 0 ≤ F.lattice.realCharacter m x) ∨
      ∀ x ∈ σ.val, F.lattice.realCharacter m x ≤ 0)
    (J : F.algebraicRealization.IdealSheafData) :
    ((J.comap (e[F]).hom).comap
      (pullback.fst (F.characterRuling ℂ m h) jT)).comap (eT[F,h]).hom =
        J.comap (pullback.fst (r[F,m,h]) jT) := by
  rw [← comap_comp, ← comap_comp, IsPullback.isoPullback_hom_fst,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

section ComplexCenterComparison

variable (cℂ : ℂˣ)

local notation "c" => cℂ
local notation (priority := high) "π₀" => pullback.fst (r[Φ,m,h₀]) jT
local notation (priority := high) "π₁" => pullback.fst (r[Ψ,m,h₁]) jT
local notation (priority := high) "I₀" =>
  Scheme.IdealSheafData.comap (Scheme.Hom.ker
    (Ray.binomialCenter ρ hdim (b.detDualEquiv_self v) (Ray.surjective_detCharacter ρ b) c ≫
      Iso.hom e[Φ])) π₀
local notation (priority := high) "I₁" =>
  Scheme.IdealSheafData.comap (Scheme.Hom.ker
    (Ray.binomialCenter (ρ') hdim (pivotCharacter_apply_opposite b ρ hOpp)
      (Ray.surjective_detCharacter ρ b) c ≫ Iso.hom e[Ψ])) π₁
local notation (priority := high) "J(" j ")" =>
  projectiveLine.coordinateSectionCenter (1 + C (c : ℂ) * T 1 : LaurentPolynomial ℂ) j

local notation "E₀" => eT[Φ,h₀] ≪≫
  characterRulingLaurentIso ℂ Φ m h₀ d (pivotBasis_coord_one b ρ) ep₀ en₀
local notation "E₁" => eT[Ψ,h₁] ≪≫
  characterRulingLaurentIso ℂ Ψ m h₁ d (pivotBasis_coord_one b ρ) ep₁ en₁

private theorem comap_sourceCoordinateSectionCenter :
    (J(0)).comap (E₀).hom = I₀ := by
  rw [Iso.trans_hom, comap_comp, ρ.comap_coordinateSectionCenter_characterRulingLaurentIso ℂ h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
    hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c]
  let z := ρ.binomialCenter hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c
  have hz : (z ≫ (e[Φ]).hom).ker.comap (e[Φ]).hom = z.ker :=
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion z (e[Φ]).hom
  change (z.ker.comap (pullback.fst (Φ.characterRuling ℂ m h₀) jT)).comap (eT[Φ,h₀]).hom =
    ((z ≫ (e[Φ]).hom).ker).comap π₀
  rw [← hz]
  exact comap_comparedRulingTorus b ρ h₀ _

private theorem comap_targetCoordinateSectionCenter :
    (J(1)).comap (E₁).hom = I₁ := by
  rw [Iso.trans_hom, comap_comp, (ρ').comap_coordinateSectionCenter_characterRulingLaurentIso ℂ h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ 1 (by simp [pivotBasis_zero]) hdim
    (pivotCharacter_apply_opposite b ρ hOpp) (ρ.surjective_detCharacter b) c]
  let z := (ρ').binomialCenter hdim (pivotCharacter_apply_opposite b ρ hOpp)
    (ρ.surjective_detCharacter b) c
  have hz : (z ≫ (e[Ψ]).hom).ker.comap (e[Ψ]).hom = z.ker :=
    Scheme.Hom.comap_ker_comp_of_isClosedImmersion z (e[Ψ]).hom
  change (z.ker.comap (pullback.fst ((Ψ).characterRuling ℂ m h₁) jT)).comap (eT[Ψ,h₁]).hom =
    ((z ≫ (e[Ψ]).hom).ker).comap π₁
  rw [← hz]
  exact comap_comparedRulingTorus b ρ h₁ _

end ComplexCenterComparison

local notation "E₀" => characterRulingLaurentIso K Φ m h₀ d (pivotBasis_coord_one b ρ) ep₀ en₀
local notation "E₁" => characterRulingLaurentIso K Ψ m h₁ d (pivotBasis_coord_one b ρ) ep₁ en₁

private def sourceLaurentBlowupIso : (I₀).blowup ≅ (J(0)).blowup :=
  ρ.characterRulingLaurentBlowupIso K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
    hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c

private def targetLaurentBlowupIso : (I₁).blowup ≅ (J(1)).blowup :=
  (ρ').characterRulingLaurentBlowupIso K h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ 1 (by simp [pivotBasis_zero]) hdim
    (pivotCharacter_apply_opposite b ρ hOpp) (ρ.surjective_detCharacter b) c

local notation "e₀" => sourceLaurentBlowupIso b ρ hOpp c
local notation "e₁" => targetLaurentBlowupIso b ρ hOpp c

@[reassoc]
private theorem sourceLaurentBlowupIso_hom_blowupToBase :
    (e₀).hom ≫ (J(0)).blowupToBase = (I₀).blowupToBase ≫ (E₀).hom :=
  ρ.characterRulingLaurentBlowupIso_hom_comp_blowupToBase K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
    hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c

@[reassoc]
private theorem targetLaurentBlowupIso_hom_blowupToBase :
    (e₁).hom ≫ (J(1)).blowupToBase = (I₁).blowupToBase ≫ (E₁).hom :=
  (ρ').characterRulingLaurentBlowupIso_hom_comp_blowupToBase K h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ 1 (by simp [pivotBasis_zero]) hdim
    (pivotCharacter_apply_opposite b ρ hOpp) (ρ.surjective_detCharacter b) c

/-- Over the base torus of the pivot ruling, the actual toric center blowups are isomorphic
by the elementary transformation of the projective line. Both center ideals use
the same ruling binomial, with the target center on the opposite section. -/
def Ray.mutationPivotIso : (I₀).blowup ≅ (I₁).blowup :=
  (e₀) ≪≫ projectiveLine.elementaryTransform f 0
    (pivotBinomial_ne_zero c) ≪≫ (e₁).symm

/-- The source pivot point has two lifts whose images under the elementary
transformation are distinct on the mutated surface over the ruling torus. -/
theorem Ray.exists_lifts_mutationPivotSource :
    ∃ a a' : Spec (.of K) ⟶ (I₀).blowup,
      a ≫ (I₀).blowupToBase ≫ π₀ =
        ρ.binomialCenter hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c ∧
      a ≫ (I₀).blowupToBase = a' ≫ (I₀).blowupToBase ∧
      a ≫ (ρ.mutationPivotIso b hOpp c).hom ≫ (I₁).blowupToBase ≠
        a' ≫ (ρ.mutationPivotIso b hOpp c).hom ≫ (I₁).blowupToBase := by
  let ev : L →ₐ[K] K := laurentEval ((-1 : Kˣ) * c⁻¹)
  have hroot : ev f = 0 := by
    have hmem : f ∈ Ideal.span ({f} : Set L) := Ideal.subset_span (Set.mem_singleton f)
    rw [← ker_laurentEval_neg_inv c, RingHom.mem_ker] at hmem
    exact hmem
  let hf := pivotBinomial_ne_zero c
  obtain ⟨a, ha, ha'⟩ :=
    projectiveLine.exists_elementaryTransform_lift_of_map_eq_zero f 0 hf ev.toRingHom hroot 0
  obtain ⟨a', hb, hb'⟩ :=
    projectiveLine.exists_elementaryTransform_lift_of_map_eq_zero f 0 hf ev.toRingHom hroot 1
  have hcenter := ρ.binomialCenterInRulingTorus_comp_characterRulingLaurentIso K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
    hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c
  have hproj : a ≫ (e₀).inv ≫ (I₀).blowupToBase =
      ρ.binomialCenterInRulingTorus K h₀ hdim (b.detDualEquiv_self v)
        (ρ.surjective_detCharacter b) c := by
    apply (cancel_mono (E₀).hom).mp
    simpa only [Category.assoc, ← sourceLaurentBlowupIso_hom_blowupToBase,
      Iso.inv_hom_id_assoc, ha, ev] using hcenter.symm
  refine ⟨a ≫ (e₀).inv, a' ≫ (e₀).inv, ?_, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% hproj]
    exact ρ.binomialCenterInRulingTorus_fst K h₀ hdim (b.detDualEquiv_self v)
      (ρ.surjective_detCharacter b) c
  · apply (cancel_mono (E₀).hom).mp
    simp only [Category.assoc, ← sourceLaurentBlowupIso_hom_blowupToBase,
      Iso.inv_hom_id_assoc, ha, hb]
  · intro h
    have hh := congrArg (· ≫ (E₁).hom) h
    have H (g : Spec (.of K) ⟶ (J(0)).blowup) :
        (g ≫ (e₀).inv) ≫ (ρ.mutationPivotIso b hOpp c).hom ≫ (I₁).blowupToBase ≫ (E₁).hom =
          g ≫ (projectiveLine.elementaryTransform f 0 hf).hom ≫ (J(1)).blowupToBase := by
      rw [← targetLaurentBlowupIso_hom_blowupToBase]
      simp only [Category.assoc, mutationPivotIso, Iso.trans_hom, Iso.symm_hom,
        Iso.inv_hom_id_assoc]
    simp only [Category.assoc] at H hh
    rw [H, H] at hh
    have he := ha'.symm.trans (hh.trans hb')
    rw [projectiveLine.polynomialPoint_def, projectiveLine.polynomialPoint_def,
      cancel_mono, Spec.map_inj] at he
    simpa using congrArg
      (fun g : CommRingCat.of (Polynomial L) ⟶ CommRingCat.of K ↦ g.hom Polynomial.X) he

section Divisors

open Scheme Scheme.IdealSheafData

local notation "a₀" => (-1 : Kˣ) * c⁻¹
local notation "q" => projectiveLine.polynomialPoint K (RingHom.id K) 0 (Units.val a₀)
local notation "g" =>
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({f} : Set L))))
local notation "r" => (projectiveLine L ↘ Spec (CommRingCat.of L))

private theorem comap_pivotFiber_projectiveLineTorusIsoSpecLaurent :
    (g).ker.comap (projectiveLineTorusIsoSpecLaurent K).hom =
      (q).ker.comap (projectiveLineTorusι K) := by
  let j := projectiveLineTorusPoint K (a₀)
  have hj : j ≫ (projectiveLineTorusι K) = q :=
    projectiveLineTorusPoint_comp_projectiveLineTorusι K _
  have hclosed : IsClosedImmersion (q) :=
    isClosedImmersion_of_comp_eq_id (projectiveLine K ↘ Spec (.of K)) _
      (by simp [projectiveLine.polynomialPoint_over])
  have hq : j.ker = (q).ker.comap (projectiveLineTorusι K) :=
    ker_eq_comap_of_isPullback (q)
      (IsPullback.of_vert_isIso_mono (snd := 𝟙 _) ⟨by rw [hj, Category.id_comp]⟩)
  have hg : (g).ker = (j ≫ (projectiveLineTorusIsoSpecLaurent K).hom).ker := by
    rw [projectiveLineTorusPoint_comp_projectiveLineTorusIsoSpecLaurent K, Hom.ker_Spec_map,
      Hom.ker_Spec_map, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, Ideal.mk_ker]
    exact congrArg (fun K : Ideal L ↦ ofIdealTop
      (K.map (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom)) (ker_laurentEval_neg_inv c).symm
  rw [hg, Hom.comap_ker_comp_of_isClosedImmersion, hq]

private theorem comap_pivotFiber_sourceLaurentBlowupIso :
    (g).ker.comap ((e₀).hom ≫ (J(0)).blowupToBase ≫ r) =
      (q).ker.comap ((I₀).blowupToBase ≫ π₀ ≫ Φ.characterRuling K m h₀) := by
  rw [sourceLaurentBlowupIso_hom_blowupToBase_assoc,
    characterRulingLaurentIso_hom_comp_toBase K, ← Category.assoc (I₀).blowupToBase,
    comap_comp, comap_pivotFiber_projectiveLineTorusIsoSpecLaurent, ← comap_comp,
    Category.assoc, ← pullback.condition]

local notation "E(" I ")" => IdealSheafData.comap I (IdealSheafData.blowupToBase I)

private theorem comap_exceptional_sourceLaurentBlowupIso :
    E(J(0)).comap (e₀).hom = E(I₀) :=
  ρ.comap_exceptionalIdeal_characterRulingLaurentBlowupIso K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
    hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c

private theorem comap_exceptional_targetLaurentBlowupIso :
    E(J(1)).comap (e₁).hom = E(I₁) :=
  (ρ').comap_exceptionalIdeal_characterRulingLaurentBlowupIso K h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ 1 (by simp [pivotBasis_zero]) hdim
    (pivotCharacter_apply_opposite b ρ hOpp) (ρ.surjective_detCharacter b) c

/-- On the pivot blowup over the ruling torus, the total transform of the pivot fiber
is the sum of the source exceptional divisor and the pullback of the target exceptional
divisor. This is an identity of their ideal sheaves. -/
theorem Ray.comap_pivotFiber_mutationPivotIso :
    (q).ker.comap ((I₀).blowupToBase ≫ π₀ ≫ Φ.characterRuling K m h₀) =
      E(I₀) * E(I₁).comap (ρ.mutationPivotIso b hOpp c).hom := by
  have he : (g).ker.comap ((J(0)).blowupToBase ≫ r) =
      E(J(0)) * E(J(1)).comap
        (projectiveLine.elementaryTransform f 0 (pivotBinomial_ne_zero c)).hom :=
    projectiveLine.comap_baseDivisor_elementaryTransform f 0 (pivotBinomial_ne_zero c)
  have he' := congrArg (fun J : (J(0)).blowup.IdealSheafData ↦ J.comap (e₀).hom) he
  have hinv : E(I₁).comap (e₁).inv = E(J(1)) := by
    rw [← comap_exceptional_targetLaurentBlowupIso b ρ hOpp c, ← comap_comp,
      Iso.inv_hom_id, comap_id]
  rw [← comap_comp, comap_pivotFiber_sourceLaurentBlowupIso,
    comap_mul, comap_exceptional_sourceLaurentBlowupIso, ← comap_comp] at he'
  simpa only [mutationPivotIso, Iso.trans_hom, Iso.symm_hom, comap_comp, hinv] using he'

end Divisors

section Boundary

open Scheme.IdealSheafData

local notation "r" => Φ.mutationFanRayEquiv b hv hp hOpp
local notation "D(" j ")" => projectiveLine.coordinateSectionCenter (0 : L) j
local notation "S(" I ", " D ")" =>
  Scheme.Hom.ker (Scheme.IdealSheafData.blowupMap I (Scheme.IdealSheafData.subschemeι D))

variable (hΦ : Φ.IsRegular) (τ : Φ.Ray)

local notation "hΨ" => Iff.mpr (Φ.isRegular_mutationFan_iff b hv hp hOpp) hΦ
local notation "D₀" => comap (Φ.rayDivisorIdeal K hΦ τ) π₀
local notation "D₁" => comap (rayDivisorIdeal K (Ψ) hΨ (r τ)) π₁

private theorem comap_sourceLaurentBlowupIso_strictTransform
    (A : (projectiveLine L).IdealSheafData) :
    (S(J(0), A)).comap (e₀).hom = S(I₀, A.comap (E₀).hom) := by
  have hCenter : (J(0)).comap (E₀).hom = I₀ :=
    ρ.comap_coordinateSectionCenter_characterRulingLaurentIso K h₀ d
      (pivotBasis_coord_one b ρ) ep₀ en₀ 0 (by simp [pivotBasis_zero])
      hdim (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) c
  have : IsLocallyNoetherian (projectiveLine L) :=
    LocallyOfFiniteType.isLocallyNoetherian ((E₀).inv ≫ π₀)
  rw [eq_blowupIso_hom (E₀) hCenter.symm (sourceLaurentBlowupIso_hom_blowupToBase b ρ hOpp c),
    comap_ker_blowupMap_subschemeι_blowupIso (J(0)) A (E₀) hCenter]

private theorem comap_targetLaurentBlowupIso_strictTransform
    (A : (projectiveLine L).IdealSheafData) :
    (S(J(1), A)).comap (e₁).hom = S(I₁, A.comap (E₁).hom) := by
  have hCenter : (J(1)).comap (E₁).hom = I₁ :=
    (ρ').comap_coordinateSectionCenter_characterRulingLaurentIso K h₁ d
      (pivotBasis_coord_one b ρ) ep₁ en₁ 1 (by simp [pivotBasis_zero]) hdim
      (pivotCharacter_apply_opposite b ρ hOpp) (ρ.surjective_detCharacter b) c
  have : IsLocallyNoetherian (projectiveLine L) :=
    LocallyOfFiniteType.isLocallyNoetherian ((E₀).inv ≫ π₀)
  rw [eq_blowupIso_hom (E₁) hCenter.symm (targetLaurentBlowupIso_hom_blowupToBase b ρ hOpp c),
    comap_ker_blowupMap_subschemeι_blowupIso (J(1)) A (E₁) hCenter]

private theorem mutationFanRayEquiv_primitiveGenerator_eq (j : Fin 2)
    (hτ : τ.primitiveGenerator = if j = 0 then v else -v) :
    (r τ).primitiveGenerator = if j = 0 then v else -v := by
  rw [mutationFanRayEquiv_primitiveGenerator, hτ]
  split <;> simp only [← Basis.detDualEquiv_apply, map_neg, LinearMap.neg_apply,
    Basis.detDualEquiv_self, neg_zero, max_self, zero_smul, add_zero]

private theorem comap_mutationPivotIso_strictTransform
    (A : (projectiveLine L).IdealSheafData)
    (hA : (S(J(1), A)).comap
      (projectiveLine.elementaryTransform f 0 (pivotBinomial_ne_zero c)).hom = S(J(0), A)) :
    (S(I₁, A.comap (E₁).hom)).comap (ρ.mutationPivotIso b hOpp c).hom =
      S(I₀, A.comap (E₀).hom) := by
  rw [← comap_targetLaurentBlowupIso_strictTransform b ρ hOpp c A, ← comap_comp]
  simp only [Ray.mutationPivotIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [comap_comp, hA, comap_sourceLaurentBlowupIso_strictTransform b ρ hOpp c A]

/-- Over the base torus of the pivot ruling, elementary transformation pulls back the
strict-transform ideal of each horizontal toric boundary divisor to the strict-transform
ideal of the corresponding ray. -/
theorem Ray.comap_rayBoundaryIdeal_mutationPivotIso (j : Fin 2)
    (hτ : τ.primitiveGenerator = if j = 0 then v else -v) :
    (S(I₁, D₁)).comap (ρ.mutationPivotIso b hOpp c).hom = S(I₀, D₀) := by
  have ht := mutationFanRayEquiv_primitiveGenerator_eq b ρ hOpp τ j hτ
  have hD₀ := τ.comap_coordinateSection_characterRulingLaurentIso K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ hΦ j (by simpa only [pivotBasis_zero] using hτ)
  have hD₁ := (r τ).comap_coordinateSection_characterRulingLaurentIso K h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ hΨ j (by simpa only [pivotBasis_zero] using ht)
  rw [← hD₀, ← hD₁]
  exact comap_mutationPivotIso_strictTransform b ρ hOpp c (D(j))
    (projectiveLine.comap_ker_blowupMap_coordinateSectionCenter_elementaryTransform
      f 0 (pivotBinomial_ne_zero c) j)

local notation "B₀" => Φ.toricBoundaryIdeal K (Nonempty.intro (Ray.toCone Φ ρ))
local notation "B₁" => toricBoundaryIdeal K (Ψ) (Nonempty.intro (Ray.toCone (Ψ) (r ρ)))

include hΦ in
private theorem comap_restrictedBoundaryIdeal_mutationPivotIso :
    (S(I₁, comap (B₁) π₁)).comap (ρ.mutationPivotIso b hOpp c).hom =
      S(I₀, comap (B₀) π₀) := by
  have hB₀ := Φ.comap_boundaryIdeal_characterRulingLaurentIso K h₀ d
    (pivotBasis_coord_one b ρ) ep₀ en₀ hΦ
  have hB₁ := (Ψ).comap_boundaryIdeal_characterRulingLaurentIso K h₁ d
    (pivotBasis_coord_one b ρ) ep₁ en₁ hΨ
  rw [hB₀, hB₁]
  apply comap_mutationPivotIso_strictTransform b ρ hOpp c
  have : IsReduced (D(0)).subscheme :=
    projectiveLine.isReduced_subscheme_coordinateSectionCenter_zero 0
  have : IsReduced (D(1)).subscheme :=
    projectiveLine.isReduced_subscheme_coordinateSectionCenter_zero 1
  rw [ker_blowupMap_subschemeι_inf, ker_blowupMap_subschemeι_inf, comap_inf_of_isIso]
  exact congrArg₂ (· ⊓ ·)
    (projectiveLine.comap_ker_blowupMap_coordinateSectionCenter_elementaryTransform
      f 0 (pivotBinomial_ne_zero c) 0)
    (projectiveLine.comap_ker_blowupMap_coordinateSectionCenter_elementaryTransform
      f 0 (pivotBinomial_ne_zero c) 1)

include hΦ in
/-- Over the base torus of the pivot ruling, mutation identifies the restrictions
of the strict-transform ideals of the full reduced toric boundaries. -/
theorem Ray.comap_boundaryIdeal_mutationPivotIso :
    ((S(Ray.mutationTargetCenterIdeal b ρ hOpp c, B₁)).comap
        (ρ.mutationPivotTargetBlowupι b hOpp c)).comap (ρ.mutationPivotIso b hOpp c).hom =
      (S(Ray.mutationSourceCenterIdeal b ρ c, B₀)).comap
        (ρ.mutationPivotSourceBlowupι b hOpp c) := by
  have hSource := comap_ker_blowupMap_subschemeι_blowupMap_of_isOpenImmersion
    (ρ.mutationSourceCenterIdeal b c) (B₀) (π₀)
  have hTarget := comap_ker_blowupMap_subschemeι_blowupMap_of_isOpenImmersion
    (ρ.mutationTargetCenterIdeal b hOpp c) (B₁) (π₁)
  exact (congrArg (fun A ↦ A.comap (ρ.mutationPivotIso b hOpp c).hom) hTarget).trans
    ((comap_restrictedBoundaryIdeal_mutationPivotIso b ρ hOpp c hΦ).trans hSource.symm)

end Boundary

section Torus

local notation "G" => AddMonoidAlgebra K (N →+ ℤ)
local notation "S" => Localization.Away (single (0 : N →+ ℤ) (1 : K) + single m (c : K))
local notation "𝕋" => Spec (CommRingCat.of S)
local notation "ℓ" => Spec.algebraMap G S
local notation "a" => LinearMap.toAddMonoidHom (Basis.coord d 0)
local notation "z(" n ")" => (algebraMap G S) (single n 1)
local notation "zu(" n ")" =>
  MonoidHom.toHomUnits (MonoidHom.comp (RingHom.toMonoidHom (algebraMap G S))
    (AddMonoidAlgebra.of K (N →+ ℤ))) (ofAdd n)
local notation "k" => (laurentEval zu(m) : L →ₐ[K] S)
local notation "A" => @mutationTorusChartAlgEquiv N _ b v K (c : K) _
local notation "t" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (AlgEquiv.toAlgHom A)))
section ComplexComparison

local notation "eG(" F ")" => AlgEquiv.trans (denseTorusCoordinateRingEquiv (lattice F))
  (AlgEquiv.symm (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (N →+ ℤ)))
local notation "aG(" F ")" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (AlgEquiv.toAlgHom (eG(F)))))

local notation "aM(" F ")" =>
  Spec.map (CommRingCat.ofHom
    (AlgHom.toRingHom (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ
      (AddSubmonoid.subtype (dualSemigroup (lattice F) ⊥)))))
local notation "ιT[" F "," h "," hF "]" =>
  (aM(F) ≫ Fan.denseTorusιRulingTorus ℂ F m h hF ≫ Iso.inv eT[F,h])

private theorem comparedRulingTorus_denseTorus_fst (F : Fan i)
    (h : ∀ σ : F.cones, (∀ x ∈ σ.val, 0 ≤ F.lattice.realCharacter m x) ∨
      ∀ x ∈ σ.val, F.lattice.realCharacter m x ≤ 0) (hF : Nonempty F.cones) :
    ιT[F,h,hF] ≫ pullback.fst (r[F,m,h]) jT = aG(F) ≫ F.denseTorusι hF := by
  apply (cancel_mono (e[F]).inv).mp
  simp only [Category.assoc]
  rw [IsPullback.isoPullback_inv_fst,
    denseTorusιRulingTorus_fst,
    F.denseTorusι_eq_affineToricChartι hF (F.bot_mem hF.some.property),
    F.affineToricChartι_finiteFanSchemeComplexIso_inv,
    affineToricSchemeIsoAddMonoidAlgebraSpec_hom_left,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  congr 2
  apply CommRingCat.hom_ext
  let g := AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (dualSemigroup F.lattice ⊥).subtype
  let toMultiplicative := (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
    (dualSemigroup F.lattice ⊥)).toAlgHom
  change g.toRingHom = ((eG(F)).toAlgHom.comp toMultiplicative).toRingHom
  apply congrArg AlgHom.toRingHom
  apply AddMonoidAlgebra.algHom_ext
  · intro u
    simp only [g, toMultiplicative, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom,
      AlgEquiv.coe_trans, Function.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
      denseTorusCoordinateRingEquiv_single]
    apply (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (N →+ ℤ)).injective
    rw [AlgEquiv.apply_symm_apply, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]
    rfl
  · exact Subsingleton.elim _ _

end ComplexComparison

local notation "g(" F ")" =>
  AddMonoidAlgebra.mapDomainAlgHom K K (AddSubmonoid.subtype (dualSemigroup (lattice F) ⊥))
local notation "aG(" F ")" =>
  Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (g(F))))

private theorem laurentEval_pivotBinomial : k f =
    (awayBinomialUnit 1 (c : K) m : S) := by
  have hz : (zu(m) : S) = z(m) := rfl
  have hc : (algebraMap K G) (c : K) * single m 1 = single m (c : K) := by
    rw [← Algebra.smul_def]
    simp
  rw [map_add, map_one, map_mul, laurentEval_T_one, hz, coe_awayBinomialUnit,
    AlgHom.apply_laurentPolynomial_C, IsScalarTower.algebraMap_eq K G S]
  simp only [RingHom.comp_apply, ← map_mul, hc, ← AddMonoidAlgebra.one_def, map_add, map_one]

private theorem polynomialPoint_pivotBase (F : Fan i)
    (hs : ∀ σ : F.cones, (∀ x ∈ σ.val, 0 ≤ F.lattice.realCharacter m x) ∨
      ∀ x ∈ σ.val, F.lattice.realCharacter m x ≤ 0)
    (hFpos : hull ℝ {i (d 0)} ∈ F.cones) (hFneg : hull ℝ {-i (d 0)} ∈ F.cones)
    (hF : Nonempty F.cones) :
    ℓ ≫ aG(F) ≫ F.denseTorusιRulingTorus K m hs hF ≫
        (F.characterRulingLaurentIso K m hs d (pivotBasis_coord_one b ρ) hFpos hFneg).hom =
      projectiveLine.polynomialPoint L (AlgHom.toRingHom k) 1 z(-a) := by
  rw [F.additiveDenseTorus_comp_characterRulingLaurentIso K m hs d (pivotBasis_coord_one b ρ)
    hFpos hFneg hF, projectiveLine.SpecMap_polynomialPoint]
  have hk : ((Algebra.algHom K G S).comp
      (laurentEval ((AddMonoidAlgebra.of K (N →+ ℤ)).toHomUnits (ofAdd m)))) = k := by
    apply laurentEval_unique
    rw [AlgHom.comp_apply, laurentEval_T_one]
    rfl
  have hk' : (algebraMap G S).comp
      (laurentEval ((AddMonoidAlgebra.of K (N →+ ℤ)).toHomUnits (ofAdd m))).toRingHom =
      (AlgHom.toRingHom k) := congrArg AlgHom.toRingHom hk
  rw [hk']
  have hz : (zu(-a) : S) = z(-a) := rfl
  rw [← hz, ofAdd_neg, map_inv]
  exact projectiveLine.polynomialPoint_rev (AlgHom.toRingHom k) 0 zu(a)

private theorem polynomialPoint_twist :
    t ≫ projectiveLine.polynomialPoint L (AlgHom.toRingHom k) 1 z(-a) =
      projectiveLine.polynomialPoint L (AlgHom.toRingHom k) 1 (k f * z(-a)) := by
  rw [projectiveLine.SpecMap_polynomialPoint]
  have ha : a v = 1 := by
    calc a v = a (d 0) := congrArg a (pivotBasis_zero b ρ).symm
      _ = 1 := by simp
  have hk : (A).toAlgHom.comp k = k := by
    apply laurentEval_unique
    simp [MonoidHom.coe_toHomUnits, AddMonoidAlgebra.of_apply,
      LinearMap.toAddMonoidHom_coe, b.detDualEquiv_self]
  have hk' : (A).toAlgHom.toRingHom.comp (AlgHom.toRingHom k) =
      (AlgHom.toRingHom k) := congrArg AlgHom.toRingHom hk
  rw [hk']
  congr 1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.toAlgHom_apply]
  rw [mutationTorusChartAlgEquiv_single, laurentEval_pivotBinomial,
    AddMonoidHom.neg_apply, ha, neg_neg, zpow_one, mul_comm]

private def sourcePolynomialLift : 𝕋 ⟶ (projectiveLine.coordinateSectionCenter f 0).blowup :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (AlgHom.toRingHom k) z(-a))) ≫
    projectiveLine.sectionBlowupOppositeChartι f 0

private theorem sourcePolynomialLift_blowupToBase :
    sourcePolynomialLift b ρ c ≫ (projectiveLine.coordinateSectionCenter f 0).blowupToBase =
      projectiveLine.polynomialPoint L (AlgHom.toRingHom k) 1 z(-a) := by
  rw [sourcePolynomialLift, Category.assoc, projectiveLine.sectionBlowupOppositeChartι_blowupToBase,
    projectiveLine.polynomialPoint_def]
  rfl

/-- The common dense torus with the pivot binomial inverted, included in the pivot blowup
over the base torus. -/
def Ray.mutationPivotTorusι : 𝕋 ⟶ (I₀).blowup :=
  sourcePolynomialLift b ρ c ≫ (e₀).inv

/-- The inclusion of the localized torus in the pivot blowup projects to the usual
torus chart of the source fan. -/
@[reassoc]
theorem Ray.mutationPivotTorusι_blowupToBase :
    (ρ.mutationPivotTorusι b hOpp c) ≫ (I₀).blowupToBase =
      ℓ ≫ aG(Φ) ≫ Φ.denseTorusιRulingTorus K m h₀ ⟨ρ.toCone⟩ := by
  rw [← cancel_mono (E₀).hom]
  simp only [mutationPivotTorusι, Category.assoc]
  rw [← sourceLaurentBlowupIso_hom_blowupToBase, Iso.inv_hom_id_assoc,
    sourcePolynomialLift_blowupToBase, polynomialPoint_pivotBase]

/-- On the common localized torus, the pivot isomorphism induces the binomial twist
on every character. The equality is one of morphisms into the actual target ruling
neighborhood. -/
@[reassoc]
theorem Ray.mutationPivotIso_hom_onTorus :
    (ρ.mutationPivotTorusι b hOpp c) ≫ (ρ.mutationPivotIso b hOpp c).hom ≫ (I₁).blowupToBase =
      t ≫ ℓ ≫ aG(Ψ) ≫ (Ψ).denseTorusιRulingTorus K m h₁
        ⟨(ρ').toCone⟩ := by
  rw [← cancel_mono (E₁).hom]
  simp only [mutationPivotTorusι, mutationPivotIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  have hproj : sourcePolynomialLift b ρ c ≫
        (projectiveLine.elementaryTransform f 0 (pivotBinomial_ne_zero c)).hom ≫
        (J(1)).blowupToBase =
      projectiveLine.polynomialPoint L (AlgHom.toRingHom k) 1 (k f * z(-a)) :=
    projectiveLine.elementaryTransform_hom_blowupToBase_eq_polynomialPoint
      _ _ _ (sourcePolynomialLift_blowupToBase b ρ c)
  rw [← targetLaurentBlowupIso_hom_blowupToBase, Iso.inv_hom_id_assoc,
    hproj, polynomialPoint_pivotBase, polynomialPoint_twist]

local notation "U₀" => mutationComplement Φ b h₀ (c : K)
local notation "U₁" => mutationComplement Ψ b h₁ (c : K)
local notation "C₀" => Φ.mutationComplementTorusι b (c : K) h₀ (Nonempty.intro (Ray.toCone Φ ρ))
local notation "P₀" => Scheme.IdealSheafData.blowupToBase I₀ ≫ π₀
local notation "P₁" => Scheme.IdealSheafData.blowupToBase I₁ ≫ π₁
local notation "rL" => (projectiveLine L ↘ Spec (CommRingCat.of L)) ≫
  Spec.algebraMap (Polynomial K) L ≫ projectiveLine.polynomialChartι K 0

/-- The pivot transformation preserves the ruling to the projective line, so in
particular it is a morphism over the coefficient field. -/
@[reassoc]
theorem Ray.mutationPivotIso_hom_comp_ruling :
    (ρ.mutationPivotIso b hOpp c).hom ≫ P₁ ≫ (Ψ).characterRuling K m h₁ =
      P₀ ≫ Φ.characterRuling K m h₀ := by
  have hsource :
      (e₀).hom ≫ (J(0)).blowupToBase ≫ rL = P₀ ≫ Φ.characterRuling K m h₀ := by
    rw [sourceLaurentBlowupIso_hom_blowupToBase_assoc, Category.assoc,
      characterRulingLaurentIso_hom_comp_toRuling K]
  have htarget :
      (e₁).hom ≫ (J(1)).blowupToBase ≫ rL = P₁ ≫ (Ψ).characterRuling K m h₁ := by
    rw [targetLaurentBlowupIso_hom_blowupToBase_assoc, Category.assoc,
      characterRulingLaurentIso_hom_comp_toRuling K]
  rw [← htarget, ← hsource, mutationPivotIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((e₀).hom ≫ ·)
    (projectiveLine.elementaryTransform_hom_over_assoc f 0 (pivotBinomial_ne_zero c) _)

local notation "W" => pullback P₀ (Scheme.Opens.ι U₀)

private theorem center_comap_mutationComplement_eq_top {F : Fan i}
    (h : ∀ σ : F.cones, (∀ x ∈ σ.val, 0 ≤ F.lattice.realCharacter m x) ∨
      ∀ x ∈ σ.val, F.lattice.realCharacter m x ≤ 0)
    (p : Spec (CommRingCat.of K) ⟶ F.finiteFanScheme K)
    (hpq : p ≫ F.characterRuling K m h =
      projectiveLine.polynomialPoint K (RingHom.id K) 0 (-(↑c⁻¹ : K))) :
    p.ker.comap (F.mutationComplement b h (c : K)).ι = ⊤ := by
  let q := projectiveLine.polynomialPoint K (RingHom.id K) 0 (-(↑c⁻¹ : K))
  let J := q.ker.comap (F.characterRuling K m h)
  have hle : J ≤ p.ker := by
    dsimp only [J, q]
    rw [← hpq, Scheme.Hom.ker_comp]
    exact Scheme.IdealSheafData.comap_map_le _ _
  have htop : J.comap (F.mutationComplement b h (c : K)).ι = ⊤ := by
    rw [Scheme.IdealSheafData.comap_eq_top_iff, ← mutationComplement_eq_compl_support]
    simp
  exact top_le_iff.mp (htop ▸ Scheme.IdealSheafData.comap_mono _ hle)

/-- The source center is absent from the complement of the pivot fiber. -/
theorem Ray.mutationSourceCenterIdeal_comap_complement :
    (ρ.mutationSourceCenterIdeal b c).comap (U₀).ι = ⊤ :=
  center_comap_mutationComplement_eq_top b ρ c h₀ _
    (ρ.binomialCenter_comp_characterRuling K h₀ hdim (b.detDualEquiv_self v)
      (ρ.surjective_detCharacter b) c)

/-- The target center is absent from the complement of the same pivot fiber. -/
theorem Ray.mutationTargetCenterIdeal_comap_complement :
    (ρ.mutationTargetCenterIdeal b hOpp c).comap (U₁).ι = ⊤ :=
  center_comap_mutationComplement_eq_top b ρ c h₁ _
    ((ρ').binomialCenter_comp_characterRuling K h₁ hdim (pivotCharacter_apply_opposite b ρ hOpp)
      (ρ.surjective_detCharacter b) c)

private theorem comap_pivotSourceIdeal_on_complement :
    (I₀).comap (pullback.fst π₀ (U₀).ι) = ⊤ := by
  rw [Ray.mutationPivotSourceIdeal, ← Scheme.IdealSheafData.comap_comp, pullback.condition,
    Scheme.IdealSheafData.comap_comp, ρ.mutationSourceCenterIdeal_comap_complement b hOpp c,
    Scheme.IdealSheafData.comap_top]

private theorem isOpenImmersion_pivotOverlap_snd :
    IsOpenImmersion (pullback.snd P₀ (U₀).ι) := by
  let g := pullback.fst π₀ (U₀).ι
  let q := pullback.snd π₀ (U₀).ι
  have : IsIso (((I₀).comap g).blowupToBase) := by
    apply (Scheme.IdealSheafData.isIso_blowupToBase_iff _).mpr
    rw [comap_pivotSourceIdeal_on_complement b ρ hOpp c]
    exact Scheme.IdealSheafData.isEffectiveCartier_top _
  have H := ((I₀).isPullback_blowupMap_of_flat g).flip.paste_vert
    (IsPullback.of_hasPullback π₀ (U₀).ι)
  have h : IsOpenImmersion (H.isoPullback.hom ≫ pullback.snd P₀ (U₀).ι) := by
    rw [H.isoPullback_hom_snd]
    exact inferInstanceAs (IsOpenImmersion (_ ≫ q))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion H.isoPullback.hom]
  exact h

private theorem mutationPivotTorusι_comp_ambient :
    (ρ.mutationPivotTorusι b hOpp c) ≫ P₀ = Φ.mutationTorusι b (c : K) ⟨ρ.toCone⟩ := by
  rw [Ray.mutationPivotTorusι_blowupToBase_assoc, denseTorusιRulingTorus_fst,
    mutationTorusι_def]

private def pivotOverlapTorusι : 𝕋 ⟶ W :=
  pullback.lift (ρ.mutationPivotTorusι b hOpp c) C₀ (by
    rw [mutationPivotTorusι_comp_ambient, mutationComplementTorusι_comp_ι])

private theorem isDominant_pivotOverlapTorusι_comp_snd :
    IsDominant (pivotOverlapTorusι b ρ hOpp c ≫ pullback.snd P₀ (U₀).ι) := by
  rw [pivotOverlapTorusι, pullback.lift_snd]
  exact Φ.isDominant_mutationComplementTorusι b (c : K) h₀ hv ⟨ρ.toCone⟩

/-- The elementary transformation of the pivot blowups and the toric mutation on
the fiber complements agree on their entire scheme-theoretic overlap. -/
theorem Ray.mutationPivotIso_hom_agrees_on_overlap :
    pullback.fst P₀ (U₀).ι ≫ (ρ.mutationPivotIso b hOpp c).hom ≫ P₁ =
      pullback.snd P₀ (U₀).ι ≫ (Φ.mutationComplementIso b (c : K) hv hp hOpp).hom ≫ (U₁).ι := by
  have := isOpenImmersion_pivotOverlap_snd b ρ hOpp c
  have : IsReduced W := isReduced_of_isOpenImmersion (pullback.snd P₀ (U₀).ι)
  let j := pivotOverlapTorusι b ρ hOpp c
  have : IsDominant (j ≫ pullback.snd P₀ (U₀).ι) :=
    isDominant_pivotOverlapTorusι_comp_snd b ρ hOpp c
  have : IsDominant j := IsDominant.of_comp_of_isOpenImmersion j (pullback.snd P₀ (U₀).ι)
  apply AlgebraicGeometry.ext_of_isDominant j
  simp only [j, pivotOverlapTorusι, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  rw [Ray.mutationPivotIso_hom_onTorus_assoc, denseTorusιRulingTorus_fst,
    mutationComplementTorusι_comp_mutationComplementIso_hom_assoc Φ b (c : K)
      hv hp hOpp ⟨ρ.toCone⟩ ⟨(ρ').toCone⟩, mutationComplementTorusι_comp_ι,
    mutationTorusι_def]

/-- The complement comparison preserves the map to the projective-line ruling. -/
@[reassoc]
theorem Ray.mutationComplementIso_hom_comp_ruling :
    (Φ.mutationComplementIso b (c : K) hv hp hOpp).hom ≫ (U₁).ι ≫
        (Ψ).characterRuling K m h₁ =
      (U₀).ι ≫ Φ.characterRuling K m h₀ := by
  let p := pullback.snd P₀ (U₀).ι
  have : IsDominant (pivotOverlapTorusι b ρ hOpp c ≫ p) :=
    isDominant_pivotOverlapTorusι_comp_snd b ρ hOpp c
  have : IsDominant p := IsDominant.of_comp (pivotOverlapTorusι b ρ hOpp c) p
  apply AlgebraicGeometry.ext_of_isDominant p
  have heq := congrArg (fun g ↦ g ≫ (Ψ).characterRuling K m h₁)
    (ρ.mutationPivotIso_hom_agrees_on_overlap b hOpp c)
  have hr := ρ.mutationPivotIso_hom_comp_ruling b hOpp c
  have hcond : pullback.fst P₀ (U₀).ι ≫ P₀ ≫ Φ.characterRuling K m h₀ =
      p ≫ (U₀).ι ≫ Φ.characterRuling K m h₀ := by
    dsimp only [p]
    rw [pullback.condition_assoc]
  simp only [Category.assoc] at hr hcond heq
  rw [hr, hcond] at heq
  exact heq.symm

end Torus

end TauCeti.Toric.Fan
