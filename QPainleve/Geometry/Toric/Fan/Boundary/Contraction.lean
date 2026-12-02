/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
public import QPainleve.AlgebraicGeometry.Morphisms.Modification.IsoLocus
public import QPainleve.Geometry.Toric.BaseChange.Translation
public import QPainleve.Geometry.Toric.Fan.Boundary.Prime
public import QPainleve.Geometry.Toric.Fan.Boundary.Valuation

import QPainleve.AlgebraicGeometry.OrderOfVanishing.IsoLocus
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Fan.Boundary.Automorphism

/-!
# Boundary orders on contracted toric models

Every prime of the contracted boundary determines a strict ray prime on the ordered
internal blowup model. Its valuation is the toric ray valuation on rational functions
identified by the two projections. For finite-index charges this identifies the
boundary component from the orders of the scaled charge characters. Lifts of torus
translations preserve this correspondence.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative QPainleve.BlowupTower
open TauCeti.AlgebraicGeometry Scheme.IdealSheafData

local notation "translation[" F "," χ "]" =>
  (CategoryTheory.Iso.symm (TauCeti.Toric.Fan.finiteFanSchemeComplexIso F) ≪≫
    TauCeti.Toric.Fan.torusTranslationIso ℂ F χ ≪≫
    TauCeti.Toric.Fan.finiteFanSchemeComplexIso F)

namespace TauCeti.Toric.Fan

section

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] (hΦ : Φ.IsRegular)
  (b : Module.Basis (Fin 2) ℤ N) {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)

local notation "P" => internalBlowupTower b s c
local notation "B" => Scheme.Hom.ker (WithBoundary.boundaryι (Sigma.snd P))
local notation "π" => toBase (WithBoundary.toTower (Sigma.snd P))
local notation "F" => Φ.algebraicRealization

variable {X : Scheme} [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
  {D : X.IdealSheafData} (p : (internalBlowupTower b s c).1 ⟶ X) [IsModification p]
  (hD : (D.comap p).support =
    (Scheme.Hom.ker (WithBoundary.boundaryι (internalBlowupTower b s c).2)).support)

local notation "R" => internalBlowupBoundaryPrimeEquiv hΦ b s c

/-- The boundary primes on a contraction of an ordered toric model embed into the rays of
the presenting fan by taking strict transforms. -/
def contractedBoundaryRayEmbedding : D.boundaryPrimes ↪ Φ.Ray := by
  let : IsIntegral (P).1 := isIntegral_internalBlowupTower b s c hΦ
  exact (D.strictBoundaryPrimeEmbedding p hD).trans (R).symm.toEmbedding

/-- The ray assigned to a contracted boundary prime projects to that prime from the
ordered model. -/
@[simp]
theorem contraction_internalBlowupBoundaryPrimeEquiv (x : D.boundaryPrimes) :
    p ((R) (contractedBoundaryRayEmbedding hΦ b s c p hD x)).val = x.val := by
  let : IsIntegral (P).1 := isIntegral_internalBlowupTower b s c hΦ
  simpa only [contractedBoundaryRayEmbedding, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using
    D.strictBoundaryPrimeEmbedding_apply_comp p hD x

/-- A ray represents a boundary prime of the contraction exactly when its strict prime
on the ordered model maps to that prime. -/
theorem contractedBoundaryRayEmbedding_eq_iff (x : D.boundaryPrimes) (ρ : Φ.Ray) :
    contractedBoundaryRayEmbedding hΦ b s c p hD x = ρ ↔ p ((R) ρ).val = x.val := by
  let : IsIntegral (P).1 := isIntegral_internalBlowupTower b s c hΦ
  rw [contractedBoundaryRayEmbedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_eq]
  exact D.strictBoundaryPrimeEmbedding_eq_iff p hD x ((R) ρ)

/-- A ray survives the contraction exactly when its strict prime projects to a
boundary prime downstairs. -/
theorem mem_range_contractedBoundaryRayEmbedding_iff (ρ : Φ.Ray) :
    ρ ∈ Set.range (contractedBoundaryRayEmbedding hΦ b s c p hD) ↔
      p ((R) ρ).val ∈ D.boundaryPrimes := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [contraction_internalBlowupBoundaryPrimeEquiv] using x.property
  · intro h
    exact ⟨⟨_, h⟩, (contractedBoundaryRayEmbedding_eq_iff hΦ b s c p hD ⟨_, h⟩ ρ).mpr rfl⟩

/-- The uncontracted rays are exactly the strict primes over the isomorphism locus. -/
theorem mem_range_contractedBoundaryRayEmbedding_iff_mem_isoLocus (ρ : Φ.Ray) :
    ρ ∈ Set.range (contractedBoundaryRayEmbedding hΦ b s c p hD) ↔
      p ((R) ρ).val ∈ p.isoLocus := by
  have := isIntegral_internalBlowupTower b s c hΦ
  rw [mem_range_contractedBoundaryRayEmbedding_iff]
  apply D.mem_boundaryPrimes_iff_mem_isoLocus_of_mem_boundaryPrimes_comap
  rw [boundaryPrimes_eq_of_support_eq hD]
  exact ((R) ρ).property

local notation "ρₓ" x:arg => contractedBoundaryRayEmbedding hΦ b s c p hD x

/-- A function on the toric surface, transported to the contraction via the ordered
model, has the same order along a contracted boundary prime as along its presenting ray. -/
theorem ord_contracted_toric_boundary (x : D.boundaryPrimes) (a : (F).functionField) :
    let := isIntegral_internalBlowupTower b s c hΦ
    let := isModification_internalBlowupTower_toBase b s c hΦ
    let := p.isIso_functionFieldMap_of_isModification
    X.ord (CategoryTheory.inv p.functionFieldMap ((π).functionFieldMap a)) x.val =
      (F).ord a (Φ.rayBoundaryPoint hΦ (ρₓ x)).val := by
  intro _ _ _
  have : IsNoetherian (P).1 := (WithBoundary.toTower (Sigma.snd P)).isNoetherian
  let y := ((R) (ρₓ x)).val
  have hpy : p y = x.val := contraction_internalBlowupBoundaryPrimeEquiv hΦ b s c p hD x
  have hπy : π y = (Φ.rayBoundaryPoint hΦ (ρₓ x)).val :=
    toBase_internalBlowupBoundaryPrimeEquiv hΦ b s c _
  have hp := p.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp x.property).2
  have hπ := (π).mem_isoLocus_of_coheight_eq_one (Φ.rayBoundaryPoint hΦ (ρₓ x)).property
  rw [← hpy, ← p.ord_functionFieldMap_of_mem_isoLocus (hpy.symm ▸ hp), IsIso.inv_hom_id_apply]
  rw [(π).ord_functionFieldMap_of_mem_isoLocus (hπy.symm ▸ hπ), hπy]

local notation "Xchar" l:arg =>
  algebraMap ℂ (Scheme.functionField F) (c l : ℂ) *
    Φ.character (ofAdd (LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator (s l)))))

/-- The orders of the scaled charge functions on the contraction are the determinant
order vector of the corresponding ray. -/
theorem ord_contracted_toric_boundary_chargeCharacter (x : D.boundaryPrimes) (l : Fin n) :
    let := isIntegral_internalBlowupTower b s c hΦ
    let := isModification_internalBlowupTower_toBase b s c hΦ
    let := p.isIso_functionFieldMap_of_isModification
    X.ord (CategoryTheory.inv p.functionFieldMap ((π).functionFieldMap (Xchar l))) x.val =
      rayBoundaryOrders b s (ρₓ x) l := by
  intro _ _ _
  rw [ord_contracted_toric_boundary hΦ b s c p hD]
  simp only [ord_rayBoundaryPoint_mul_character, rayBoundaryOrders_apply,
    LinearMap.toAddMonoidHom_coe, Module.Basis.detDualEquiv_apply]

/-- Searching the rays of a numbered contracted boundary recovers the index of a prime
exactly when its scaled charge functions have the specified orders. The finite-index
condition makes that index unique. -/
theorem boundaryRayOfOrders_eq_some_iff_ord_contracted
    {m : ℕ} (boundary : Fin m ↪ D.boundaryPrimes) (orders : Fin n → ℤ)
    (hindex : (rayChargeMap s).range.toAddSubgroup.index ≠ 0) (j : Fin m) :
    let := isIntegral_internalBlowupTower b s c hΦ
    let := isModification_internalBlowupTower_toBase b s c hΦ
    let := p.isIso_functionFieldMap_of_isModification
    boundaryRayOfOrders b s (boundary.trans (contractedBoundaryRayEmbedding hΦ b s c p hD))
      orders = some j ↔ ∀ l,
      X.ord (CategoryTheory.inv p.functionFieldMap ((π).functionFieldMap (Xchar l)))
        (boundary j).val = orders l := by
  intro _ _ _
  rw [boundaryRayOfOrders_eq_some_iff _ _ _ _ hindex]
  simp only [ord_contracted_toric_boundary_chargeCharacter hΦ b s c p hD,
    Function.Embedding.trans_apply, funext_iff]

end

section BoundaryPrimes

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  {X : Scheme} [IsIntegral X] (hΦ : Φ.IsRegular) {X' : Scheme} [IsIntegral X']
  (a a' : Fin n → ℂˣ)

local notation "F" => Φ.algebraicRealization

local notation "M" a:arg => internalBlowupTower b s a
local notation "π₁" => toBase (WithBoundary.toTower (Sigma.snd (M a')))

/-- A translating lift on ordered internal blowups sends the strict prime indexed
by a ray to the strict prime indexed by that same ray. -/
theorem apply_internalBlowupBoundaryPrimeEquiv_of_isLift_torusTranslation
    {χ : Multiplicative (N →+ ℤ) →* ℂˣ} {t : (M a).1 ≅ (M a').1}
    (ht : IsLift (translation[Φ,χ]) ((M a).2.toTower) ((M a').2.toTower) t) (ρ : Φ.Ray) :
    t.hom (internalBlowupBoundaryPrimeEquiv hΦ b s a ρ).val =
      (internalBlowupBoundaryPrimeEquiv hΦ b s a' ρ).val := by
  have := isIntegral_internalBlowupTower b s a' hΦ
  have := isModification_internalBlowupTower_toBase b s a' hΦ
  let x := (internalBlowupBoundaryPrimeEquiv hΦ b s a ρ).val
  let y := (internalBlowupBoundaryPrimeEquiv hΦ b s a' ρ).val
  have hfix := (Φ.comap_rayBoundaryIdeal_eq_iff hΦ (translation[Φ,χ]) ρ).mp
    (Φ.comap_rayBoundaryIdeal_conjugate_torusTranslation_hom hΦ χ ρ)
  have hx : (π₁) (t.hom x) = (Φ.rayBoundaryPoint hΦ ρ).val := by
    have h := congrArg (fun f : (M a).1 ⟶ F ↦ f x) ht.hom_toBase
    simpa only [x, Scheme.Hom.comp_apply, toBase_internalBlowupBoundaryPrimeEquiv, hfix]
      using h
  have hy : (π₁) y = (Φ.rayBoundaryPoint hΦ ρ).val :=
    toBase_internalBlowupBoundaryPrimeEquiv hΦ b s a' ρ
  have hρ := (π₁).mem_isoLocus_of_coheight_eq_one (Φ.rayBoundaryPoint hΦ ρ).property
  exact (π₁).injOn_preimage_isoLocus (Set.mem_preimage.mpr (hx.symm ▸ hρ))
    (Set.mem_preimage.mpr (hy.symm ▸ hρ)) (hx.trans hy.symm)

variable {D : X.IdealSheafData} {D' : X'.IdealSheafData}
  [IsNormalScheme X] [IsNormalScheme X'] [IsLocallyNoetherian X] [IsLocallyNoetherian X']
variable (p₀ : (internalBlowupTower b s a).1 ⟶ X) [IsModification p₀]
  (q₀ : (internalBlowupTower b s a').1 ⟶ X') [IsModification q₀]

/-- If an isomorphism of contractions lifts to a translation, the image of a boundary
prime is characterized by its ray in the common fan. -/
theorem apply_contractedBoundaryPrime_eq_iff_of_isLift_torusTranslation (e : X ≅ X')
    (hD : (D.comap p₀).support = (M a).2.boundaryι.ker.support)
    (hD' : (D'.comap q₀).support = (M a').2.boundaryι.ker.support)
    {χ : Multiplicative (N →+ ℤ) →* ℂˣ} {t : (M a).1 ≅ (M a').1}
    (ht : IsLift (translation[Φ,χ]) ((M a).2.toTower) ((M a').2.toTower) t)
    (htq : p₀ ≫ e.hom = t.hom ≫ q₀) (x : D.boundaryPrimes) (y : D'.boundaryPrimes) :
    e.hom x.val = y.val ↔ contractedBoundaryRayEmbedding hΦ b s a p₀ hD x =
      contractedBoundaryRayEmbedding hΦ b s a' q₀ hD' y := by
  let ρ := contractedBoundaryRayEmbedding hΦ b s a p₀ hD x
  let z := (internalBlowupBoundaryPrimeEquiv hΦ b s a ρ).val
  have hx : p₀ z = x.val := contraction_internalBlowupBoundaryPrimeEquiv hΦ b s a p₀ hD x
  have h : e.hom x.val = q₀ (internalBlowupBoundaryPrimeEquiv hΦ b s a' ρ).val := by
    rw [← hx, ← Scheme.Hom.comp_apply, htq, Scheme.Hom.comp_apply]
    exact congrArg q₀
      (apply_internalBlowupBoundaryPrimeEquiv_of_isLift_torusTranslation b s hΦ a a' ht ρ)
  rw [h]
  exact (contractedBoundaryRayEmbedding_eq_iff hΦ b s a' q₀ hD' y ρ).symm.trans eq_comm

end BoundaryPrimes

universe u

section BoundaryPrimes

variable {K : Type u} [Field K] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones]
  {n : ℕ} (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  {X : Scheme.{u}} [IsIntegral X] (hΦ : Φ.IsRegular) {X' : Scheme.{u}} [IsIntegral X']
  (a a' : Fin n → Kˣ)

local notation "F" => Φ.finiteFanScheme K

local notation "M" a:arg => internalBlowupModel b s a
local notation "π₁" => toBase (WithBoundary.toTower (Sigma.snd (M a')))

/-- A translating lift on ordered internal blowups sends the strict prime indexed
by a ray to the strict prime indexed by that same ray. -/
theorem apply_internalBlowupModelBoundaryPrimeEquiv_of_isLift_torusTranslation
    {χ : Multiplicative (N →+ ℤ) →* Kˣ} {t : (M a).1 ≅ (M a').1}
    (ht : IsLift (Φ.torusTranslationIso K χ) ((M a).2.toTower) ((M a').2.toTower) t) (ρ : Φ.Ray) :
    t.hom (internalBlowupModelBoundaryPrimeEquiv hΦ b s a ρ).val =
      (internalBlowupModelBoundaryPrimeEquiv hΦ b s a' ρ).val := by
  have := isIntegral_alongBoundary_internalCenter b s a' hΦ
  have := isModification_toBase_alongBoundary_internalCenter b s a' hΦ
  have := Φ.isNormalScheme_finiteFanScheme (R := K) hΦ
  let x := (internalBlowupModelBoundaryPrimeEquiv hΦ b s a ρ).val
  let y := (internalBlowupModelBoundaryPrimeEquiv hΦ b s a' ρ).val
  have hfix := (Φ.comap_rayDivisorIdeal_eq_iff K hΦ (Φ.torusTranslationIso K χ) ρ).mp
    (Φ.comap_rayBoundaryIdeal_torusTranslation_hom K hΦ χ ρ)
  have hx : (π₁) (t.hom x) = (Φ.rayBoundaryChartPoint (R := K) hΦ ρ).val := by
    have h := congrArg (fun f : (M a).1 ⟶ F ↦ f x) ht.hom_toBase
    simpa only [x, Scheme.Hom.comp_apply, toBase_internalBlowupModelBoundaryPrimeEquiv, hfix]
      using h
  have hy : (π₁) y = (Φ.rayBoundaryChartPoint (R := K) hΦ ρ).val :=
    toBase_internalBlowupModelBoundaryPrimeEquiv hΦ b s a' ρ
  have hρ := (π₁).mem_isoLocus_of_coheight_eq_one (Φ.rayBoundaryChartPoint (R := K) hΦ ρ).property
  exact (π₁).injOn_preimage_isoLocus (Set.mem_preimage.mpr (hx.symm ▸ hρ))
    (Set.mem_preimage.mpr (hy.symm ▸ hρ)) (hx.trans hy.symm)

variable {D : X.IdealSheafData} [IsNormalScheme X] [IsLocallyNoetherian X]
  (p₀ : (internalBlowupModel b s a).1 ⟶ X) [IsModification p₀]
  (hD : (D.comap p₀).support = (internalBlowupModel b s a).2.boundaryι.ker.support)

include hD in
/-- The strict transform of a contracted boundary prime determines its ray in the fan. -/
def contractedBoundaryRayEmbeddingOfModel : D.boundaryPrimes ↪ Φ.Ray := by
  let : IsIntegral (M a).1 := isIntegral_alongBoundary_internalCenter b s a hΦ
  exact (D.strictBoundaryPrimeEmbedding p₀ hD).trans
    (internalBlowupModelBoundaryPrimeEquiv hΦ b s a).symm.toEmbedding

/-- The ray indexing a contracted boundary prime is characterized by its image. -/
theorem contractedBoundaryRayEmbeddingOfModel_eq_iff (x : D.boundaryPrimes) (ρ : Φ.Ray) :
    contractedBoundaryRayEmbeddingOfModel b s hΦ a p₀ hD x = ρ ↔
      p₀ (internalBlowupModelBoundaryPrimeEquiv hΦ b s a ρ).val = x.val := by
  let : IsIntegral (M a).1 := isIntegral_alongBoundary_internalCenter b s a hΦ
  rw [contractedBoundaryRayEmbeddingOfModel, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Equiv.symm_apply_eq]
  exact D.strictBoundaryPrimeEmbedding_eq_iff p₀ hD x _

local notation "π" => toBase (WithBoundary.toTower (Sigma.snd (M a)))

local notation "ρₓ" x:arg => contractedBoundaryRayEmbeddingOfModel b s hΦ a p₀ hD x

/-- A function on the toric surface, transported to the contraction via the ordered
model, has the same order along a contracted boundary prime as along its presenting ray. -/
theorem ord_contracted_toric_boundaryOnModel (x : D.boundaryPrimes) (φ : (F).functionField) :
    let := isIntegral_alongBoundary_internalCenter b s a hΦ
    let := isModification_toBase_alongBoundary_internalCenter b s a hΦ
    let := p₀.isIso_functionFieldMap_of_isModification
    X.ord (CategoryTheory.inv p₀.functionFieldMap ((π).functionFieldMap φ)) x.val =
      (F).ord φ (Φ.rayBoundaryChartPoint (R := K) hΦ (ρₓ x)).val := by
  intro _ _ _
  have := Φ.isNormalScheme_finiteFanScheme (R := K) hΦ
  have : IsNoetherian (M a).1 := (WithBoundary.toTower (Sigma.snd (M a))).isNoetherian
  let y := (internalBlowupModelBoundaryPrimeEquiv hΦ b s a (ρₓ x)).val
  have hpy : p₀ y = x.val :=
    (contractedBoundaryRayEmbeddingOfModel_eq_iff b s hΦ a p₀ hD x _).mp rfl
  have hπy : π y = (Φ.rayBoundaryChartPoint (R := K) hΦ (ρₓ x)).val :=
    toBase_internalBlowupModelBoundaryPrimeEquiv hΦ b s a _
  have hp := p₀.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp x.property).2
  have hπ := (π).mem_isoLocus_of_coheight_eq_one
    (Φ.rayBoundaryChartPoint (R := K) hΦ (ρₓ x)).property
  rw [← hpy, ← p₀.ord_functionFieldMap_of_mem_isoLocus (hpy.symm ▸ hp), IsIso.inv_hom_id_apply]
  rw [(π).ord_functionFieldMap_of_mem_isoLocus (hπy.symm ▸ hπ), hπy]

local notation "Xchar" l:arg =>
  algebraMap K (Scheme.functionField F) (a l : K) *
    Φ.functionFieldCharacter K
      (ofAdd (LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator (s l)))))

/-- The orders of the scaled charge functions on the contraction are the determinant
order vector of the corresponding ray. -/
theorem ord_contracted_toric_boundary_chargeCharacterOnModel (x : D.boundaryPrimes) (l : Fin n) :
    let := isIntegral_alongBoundary_internalCenter b s a hΦ
    let := isModification_toBase_alongBoundary_internalCenter b s a hΦ
    let := p₀.isIso_functionFieldMap_of_isModification
    X.ord (CategoryTheory.inv p₀.functionFieldMap ((π).functionFieldMap (Xchar l))) x.val =
      rayBoundaryOrders b s (ρₓ x) l := by
  intro _ _ _
  rw [ord_contracted_toric_boundaryOnModel b s hΦ a p₀ hD,
    ord_rayBoundaryChartPoint_chargeCharacter b s K hΦ (ρₓ x) (a l) (a l).ne_zero]


variable {D' : X'.IdealSheafData} [IsNormalScheme X'] [IsLocallyNoetherian X']
  (q₀ : (internalBlowupModel b s a').1 ⟶ X') [IsModification q₀]

/-- If an isomorphism of contractions lifts to a translation, the image of a boundary
prime is characterized by its ray in the common fan. -/
theorem apply_contractedBoundaryPrime_eq_iff_of_isLift_torusTranslationOnModel (e : X ≅ X')
    (hD : (D.comap p₀).support = (M a).2.boundaryι.ker.support)
    (hD' : (D'.comap q₀).support = (M a').2.boundaryι.ker.support)
    {χ : Multiplicative (N →+ ℤ) →* Kˣ} {t : (M a).1 ≅ (M a').1}
    (ht : IsLift (Φ.torusTranslationIso K χ) ((M a).2.toTower) ((M a').2.toTower) t)
    (htq : p₀ ≫ e.hom = t.hom ≫ q₀) (x : D.boundaryPrimes) (y : D'.boundaryPrimes) :
    e.hom x.val = y.val ↔ contractedBoundaryRayEmbeddingOfModel b s hΦ a p₀ hD x =
      contractedBoundaryRayEmbeddingOfModel b s hΦ a' q₀ hD' y := by
  let ρ := contractedBoundaryRayEmbeddingOfModel b s hΦ a p₀ hD x
  let z := (internalBlowupModelBoundaryPrimeEquiv hΦ b s a ρ).val
  have hx : p₀ z = x.val :=
    (contractedBoundaryRayEmbeddingOfModel_eq_iff b s hΦ a p₀ hD x ρ).mp rfl
  have h : e.hom x.val = q₀ (internalBlowupModelBoundaryPrimeEquiv hΦ b s a' ρ).val := by
    rw [← hx, ← Scheme.Hom.comp_apply, htq, Scheme.Hom.comp_apply]
    exact congrArg q₀
      (apply_internalBlowupModelBoundaryPrimeEquiv_of_isLift_torusTranslation b s hΦ a a' ht ρ)
  rw [h]
  exact (contractedBoundaryRayEmbeddingOfModel_eq_iff b s hΦ a' q₀ hD' y ρ).symm.trans eq_comm


end BoundaryPrimes

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] {n : ℕ}
  (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)
  {X : Scheme} {D : X.IdealSheafData} (p : (internalBlowupTower b s c).1 ⟶ X)
  (hp : (D.comap p).support = (internalBlowupTower b s c).2.boundaryι.ker.support)

include hp in
/-- The comparison transports the boundary support of a projection to the native model. -/
theorem contractedBoundarySupport_comp_complexIso :
    (D.comap ((internalBlowupTowerComplexIso b s c).hom ≫ p)).support =
      (internalBlowupModel b s c).2.boundaryι.ker.support := by
  rw [comap_comp, support_comap, hp, ← support_comap, internalBlowupTowerComplexIso_comap_boundary]

variable [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [IsModification p]

/-- The comparison preserves the ray attached to each contracted boundary prime. -/
theorem contractedBoundaryRayEmbedding_comp_complexIso (hΦ : Φ.IsRegular) (x : D.boundaryPrimes) :
    contractedBoundaryRayEmbeddingOfModel b s hΦ c ((internalBlowupTowerComplexIso b s c).hom ≫ p)
        (contractedBoundarySupport_comp_complexIso b s c p hp) x =
      contractedBoundaryRayEmbedding hΦ b s c p hp x := by
  apply (contractedBoundaryRayEmbeddingOfModel_eq_iff b s hΦ c _ _ _ _).mpr
  simpa only [Scheme.Hom.comp_apply, ← comparison_internalBlowupBoundaryPrimeEquiv_apply_val]
    using contraction_internalBlowupBoundaryPrimeEquiv hΦ b s c p hp x

end TauCeti.Toric.Fan
