/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Data.Set.PowersetCard
public import QPainleve.Geometry.Toric.Fan.Boundary.Numbering
public import QPainleve.SignedClusterModularGroup.Realization.MarkedComparison

import Mathlib.Order.Hom.PowersetCard
import QPainleve.AlgebraicGeometry.Curves.Node.Conductor.ComponentOrder
import QPainleve.Geometry.Toric.Fan.Picard.Contraction.Surviving
import TauCeti.Data.ZMod.FinEquiv

/-!
# Numbered surviving boundary rays

In a fixed ordered toric presentation, the marked Picard pullbacks determine
which strict boundary rays survive the contractions. The oriented subdivision
and the initial component then determine the numbering of the surviving rays
and the corresponding marked boundary classes. The increasing ray offsets
give a fixed-cardinality set for computing the boundary order table.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric Scheme Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones] {r m n : ℕ} [NeZero m] [NeZero n]
  {L : Type} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
  {b : Module.Basis (Fin 2) ℤ N} {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}

local notation "S" => Spec (CommRingCat.of k₀)
local notation "XTor[" l "]" => Spec (CommRingCat.of (LaurentRing k₀ (Fin l)))
local notation "center" c:arg => (fun j : Fin _ ↦ c (ofAdd (Pi.single j 1)))

variable [PrestableFamily ((Φ.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀))]
  {γ : Type*} {a : γ → ((Φ.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀)).smoothLocus}
  {T : NodalCycleNumbering a m} {origin : ZMod m}
  {ι : L →ₗ[ℤ] Additive (LineBundleClass (Φ.finiteFanScheme k₀)) × (Fin r → ℤ)}

local notation "F" => LinearMap.BilinForm.prod (Chow.intersectionBilinForm k₀
  (Φ.finiteFanScheme k₀))
  (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))

namespace ContractedToricFiber

variable {c d : Multiplicative (Fin r → ℤ) →* k₀ˣ} {P Q : MarkedSurface k₀ n B
  (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}
  (p : ContractedToricFiber b s hΦ T origin ι c P)
  (q : ContractedToricFiber b s hΦ T origin ι d Q)

/-- Each numbered component of a contracted boundary determines its surviving toric ray. -/
def numberedBoundaryRays : ZMod n ↪ Φ.Ray :=
  (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal).toEmbedding.trans
    p.boundaryRayEmbedding

/-- The ray at a numbered component is the strict transform of its boundary prime. -/
theorem numberedBoundaryRays_apply (j : ZMod n) :
    p.numberedBoundaryRays j =
      p.boundaryRayEmbedding
        (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal j) :=
  (rfl)

/-- The numbered rays are exactly the surviving rays of the contraction. -/
theorem range_numberedBoundaryRays :
    Set.range (p.numberedBoundaryRays) =
      Set.range p.boundaryRayEmbedding := by
  rw [numberedBoundaryRays, Function.Embedding.coe_trans,
    Equiv.coe_toEmbedding,
    (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal).surjective.range_comp]

/-- A ray occurs in the boundary numbering exactly when its strict prime
projects to a boundary prime of the contracted surface. -/
theorem mem_range_numberedBoundaryRays_iff (ρ : Φ.Ray) :
    ρ ∈ Set.range (p.numberedBoundaryRays) ↔
      p.projection (Fan.internalBlowupBoundaryPrimeEquiv k₀ hΦ b s (center c) ρ).val ∈
        P.boundaryIdeal.boundaryPrimes := by
  rw [p.range_numberedBoundaryRays, boundaryRayEmbedding_def,
    Fan.mem_range_contractedBoundaryRayEmbedding_iff]

/-- A numbered toric component gives the ray of a contracted component exactly
when its generic point maps to that contracted component's generic point. -/
theorem numberedBoundaryRays_eq_iff
    (j : ZMod n) (k : ZMod m) :
    p.numberedBoundaryRays j =
        (Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component k) ↔
      p.boundaryMap (T.componentGenericPoint k) = P.cycle.componentGenericPoint j := by
  rw [numberedBoundaryRays, Function.Embedding.trans_apply, boundaryRayEmbedding_def,
    Fan.contractedBoundaryRayEmbedding_eq_iff, Fan.internalBlowupBoundaryPrime_val,
    Equiv.apply_symm_apply, ← T.componentGenericPoint_def,
    ← Scheme.Hom.comp_apply, ← p.boundary_comp, Scheme.Hom.comp_apply,
    Equiv.toEmbedding_apply, Scheme.NodalCycleNumbering.boundaryPrimeEquiv_apply_val,
    P.imageCycle_genericPoint]
  exact P.pair.hom.left.isClosedEmbedding.injective.eq_iff

/-- The starting ray is determined by the toric numbering and the chosen origin,
independently of the center parameters. -/
@[simp]
theorem numberedBoundaryRays_zero :
    p.numberedBoundaryRays 0 =
      (Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component origin) :=
  (p.numberedBoundaryRays_eq_iff 0 origin).mpr p.component_zero

/-- The orders of the independent X coordinates along the numbered boundary
components, indexed by `Fin n` for finite searches. Each row uses the surviving
toric ray of that component. -/
def numberedBoundaryOrders : Fin n → Fin r → ℤ :=
  Fan.rayBoundaryOrders b s ∘ p.numberedBoundaryRays ∘ (ZMod.finEquiv n).toEquiv

/-- The order vector of a numbered component is the order vector of its surviving ray. -/
theorem numberedBoundaryOrders_apply (j : Fin n) :
    p.numberedBoundaryOrders j =
      Fan.rayBoundaryOrders b s (p.numberedBoundaryRays ((ZMod.finEquiv n).toEquiv j)) :=
  (rfl)

/-- The order vector at component zero is determined by the toric origin. -/
@[simp]
theorem numberedBoundaryOrders_zero :
    p.numberedBoundaryOrders 0 =
      Fan.rayBoundaryOrders b s
        ((Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component origin)) := by
  have hz : (ZMod.finEquiv n).toEquiv 0 = 0 := (ZMod.finEquiv n).map_zero
  simp only [numberedBoundaryOrders_apply, hz, numberedBoundaryRays_zero]

/-- When the charges span a finite-index sublattice, distinct boundary components
have distinct order vectors. -/
theorem numberedBoundaryOrders_injective
    (hindex : (Fan.rayChargeMap s).range.toAddSubgroup.index ≠ 0) :
    Function.Injective (p.numberedBoundaryOrders) :=
  (Fan.rayBoundaryOrders_injective b s hindex).comp
    ((p.numberedBoundaryRays).injective.comp (ZMod.finEquiv n).injective)

local notation "rayAt" => Φ.rayFinEquivOfNodalCycleNumbering k₀ T origin

private theorem strictMono_boundaryRayOffset :
    StrictMono fun j : Fin n ↦ (rayAt).symm (p.numberedBoundaryRays (ZMod.finEquiv n j)) := by
  let e := Φ.rayEquivOfNodalCycleNumbering k₀ T
  have he (j : ZMod m) : (Φ.boundaryNormalizationComponentEquiv k₀).symm (T.component j) =
      e j :=
    (Equiv.symm_apply_eq _).mpr
      (Φ.boundaryNormalizationComponentEquiv_rayEquivOfNodalCycleNumbering k₀ T j).symm
  let u := (p.numberedBoundaryRays).trans e.symm.toEmbedding
  have hzero : u 0 = origin := by
    simp only [u, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      p.numberedBoundaryRays_zero, he, Equiv.symm_apply_apply]
  have hu (j : ZMod n) : p.boundaryMap (T.componentGenericPoint (u j)) =
      P.cycle.componentGenericPoint j := by
    apply (p.numberedBoundaryRays_eq_iff j (u j)).mp
    simp only [he, u, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply]
  intro j k hjk
  simpa only [Fin.lt_def,
    Fan.rayFinEquivOfNodalCycleNumbering_symm_apply, ZMod.finEquiv_symm_apply_val,
    hzero, u, Function.Embedding.trans_apply, Equiv.toEmbedding_apply] using
    p.orientedSubdivision.strictMono_componentSection u hu hjk

/-- The finite offsets of surviving toric rays in the contracted boundary numbering,
starting at the ray of component zero. -/
noncomputable def numberedBoundaryRayOffsets :
    Fin n ↪o Fin m :=
  OrderEmbedding.ofStrictMono _ (p.strictMono_boundaryRayOffset)

/-- The offset of a component is the inverse ray index applied to its surviving ray. -/
@[simp]
theorem numberedBoundaryRayOffsets_apply (j : Fin n) :
    p.numberedBoundaryRayOffsets j =
      (rayAt).symm (p.numberedBoundaryRays (ZMod.finEquiv n j)) :=
  (rfl)

/-- Membership in the offset range is equivalent to survival of the corresponding ray. -/
theorem mem_range_numberedBoundaryRayOffsets_iff
    (k : Fin m) :
    k ∈ Set.range (p.numberedBoundaryRayOffsets) ↔
      rayAt k ∈ Set.range (p.numberedBoundaryRays) := by
  simp only [Set.mem_range, numberedBoundaryRayOffsets_apply, Equiv.symm_apply_eq]
  exact ((ZMod.finEquiv n).surjective.exists
    (p := fun j ↦ p.numberedBoundaryRays j = rayAt k)).symm

/-- The offsets of the surviving rays, with cardinality given by the contracted boundary. -/
noncomputable def survivingBoundaryRayOffsets :
    Set.powersetCard (Fin m) n :=
  Set.powersetCard.ofFinEmbEquiv (p.numberedBoundaryRayOffsets)

/-- An offset belongs to the survivor set exactly when its ray survives. -/
@[simp]
theorem mem_survivingBoundaryRayOffsets (k : Fin m) :
    k ∈ p.survivingBoundaryRayOffsets ↔
      rayAt k ∈ Set.range (p.numberedBoundaryRays) :=
  (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ _).trans
    (p.mem_range_numberedBoundaryRayOffsets_iff k)

/-- Sorting the survivor set recovers the offsets in the contracted boundary numbering. -/
@[simp]
theorem orderEmbOfFin_survivingBoundaryRayOffsets :
    (p.survivingBoundaryRayOffsets).val.orderEmbOfFin
      (p.survivingBoundaryRayOffsets).prop = p.numberedBoundaryRayOffsets := by
  rw [← Set.powersetCard.ofFinEmbEquiv_symm_apply, survivingBoundaryRayOffsets,
    Equiv.symm_apply_apply]

/-- A set of the required cardinality is the survivor set if every listed ray survives. -/
theorem eq_survivingBoundaryRayOffsets_iff
    (survivors : Set.powersetCard (Fin m) n) :
    survivors = p.survivingBoundaryRayOffsets ↔
      ∀ k ∈ survivors, rayAt k ∈ Set.range (p.numberedBoundaryRays) := by
  rw [Set.powersetCard.eq_iff_subset, Finset.subset_iff]
  simp only [Set.powersetCard.mem_coe_iff, p.mem_survivingBoundaryRayOffsets]

/-- The contracted boundary numbering enumerates the surviving offsets in increasing order
from the ray of component zero. -/
theorem numberedBoundaryRays_eq_orderEmbOfFin
    (j : Fin n) :
    p.numberedBoundaryRays (ZMod.finEquiv n j) =
      rayAt ((p.survivingBoundaryRayOffsets).val.orderEmbOfFin
        (p.survivingBoundaryRayOffsets).prop j) := by
  rw [orderEmbOfFin_survivingBoundaryRayOffsets, numberedBoundaryRayOffsets_apply,
    Equiv.apply_symm_apply]

/-- The same set of surviving rays gives the same numbered rays for two contractions
with the same oriented source cycle and initial component. -/
theorem numberedBoundaryRays_eq_of_range_eq
    (hrange : Set.range (p.numberedBoundaryRays) = Set.range (q.numberedBoundaryRays)) :
    p.numberedBoundaryRays = q.numberedBoundaryRays := by
  have hr : Set.range (p.numberedBoundaryRayOffsets) =
      Set.range (q.numberedBoundaryRayOffsets) := by
    ext k
    simp only [mem_range_numberedBoundaryRayOffsets_iff, hrange]
  have h := OrderEmbedding.range_inj_of_wellFoundedLT.mp hr
  apply Function.Embedding.ext
  intro j
  obtain ⟨k, rfl⟩ := (ZMod.finEquiv n).surjective j
  exact (rayAt).symm.injective (by
    simpa only [numberedBoundaryRayOffsets_apply] using DFunLike.congr_fun h k)

variable [(Φ.finiteFanScheme k₀).IsProjectiveOver k₀]

/-- Two nodal contractions of one marked toric presentation have the same numbered
rays. The common Picard pullback determines the set of surviving rays. -/
theorem numberedBoundaryRays_eq_of_nodalContractions
    [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k₀) ↘ S)]
    (hp : p.IsNodalContraction) (hq : q.IsNodalContraction) (hsep : (F).SeparatingRight) :
    p.numberedBoundaryRays = q.numberedBoundaryRays := by
  obtain ⟨_, _, A, hA, e, he⟩ := hp.exists_tower
  obtain ⟨_, _, U, hU, f, hf⟩ := hq.exists_tower
  let G (x : LineBundleClass Q.surface) :=
    (P.picardMarking (Q.picardMarking.symm (Additive.ofMul x))).toMul
  have hG : Function.Surjective G :=
    Additive.toMul.surjective.comp
      (P.picardMarking.surjective.comp (Q.picardMarking.symm.surjective.comp
        Additive.ofMul.surjective))
  have hPic (x : LineBundleClass Q.surface) := (p.marked_pullback
    (Q.picardMarking.symm (Additive.ofMul x))).trans
    (q.marked_pullback (Q.picardMarking.symm (Additive.ofMul x))).symm
  simp only [LinearEquiv.apply_symm_apply, toMul_ofMul, ← he, ← hf] at hPic
  have hover := he.symm ▸ p.projection_over
  have hover' := hf.symm ▸ q.projection_over
  have hD := he.symm ▸ p.support_comap
  have hD' := hf.symm ▸ q.support_comap
  have hkeep := Fan.mem_boundaryPrimes_iff_of_matching_picard_markings k₀ hΦ b s
    (center c) hA e.symm hover hD (center d) hU f.symm hover' hD' hsep G hG hPic
  apply p.numberedBoundaryRays_eq_of_range_eq q
  ext ρ
  rw [p.mem_range_numberedBoundaryRays_iff, q.mem_range_numberedBoundaryRays_iff]
  simpa only [Iso.symm_hom, he, hf] using hkeep ρ

/-- Nodal contractions of one marked presentation having the same surviving rays
have the same class at each numbered boundary component. -/
theorem boundaryClass_eq_of_range_numberedBoundaryRays_eq
    (hp : p.IsNodalContraction) (hq : q.IsNodalContraction) (hι : Function.Injective ι)
    (hrange : Set.range (p.numberedBoundaryRays) =
      Set.range (q.numberedBoundaryRays)) :
    P.boundaryClass = Q.boundaryClass := by
  classical
  obtain ⟨_, _, A, hA, e, he⟩ := hp.exists_tower
  obtain ⟨_, _, U, hU, f, hf⟩ := hq.exists_tower
  have hover := he.symm ▸ p.projection_over
  have hover' := hf.symm ▸ q.projection_over
  have hD := he.symm ▸ p.support_comap
  have hD' := hf.symm ▸ q.support_comap
  have hN : Module.finrank ℤ N = 2 := by simpa using Module.finrank_eq_card_basis b
  let : SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k₀) ↘ S) := by
    rw [← hN, Φ.finiteFanScheme_over k₀]
    exact hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k₀
  let : IsModification (e.inv ≫ A.toBase) := he.symm ▸ p.modification
  let : IsModification (f.inv ≫ U.toBase) := hf.symm ▸ q.modification
  have hsurvives :
      Set.range (Fan.contractedBoundaryRayEmbedding k₀ hΦ b s (center c)
        (e.inv ≫ A.toBase) hD) =
      Set.range (Fan.contractedBoundaryRayEmbedding k₀ hΦ b s (center d)
        (f.inv ≫ U.toBase) hD') := by
    simpa only [he, hf, p.range_numberedBoundaryRays, q.range_numberedBoundaryRays,
      boundaryRayEmbedding_def] using hrange
  have hspan := (Fan.markedExceptionalSpan_eq_span_compl_survivingRays k₀ hΦ b s
      (center c) hA e.symm hD).trans
    (hsurvives ▸ (Fan.markedExceptionalSpan_eq_span_compl_survivingRays k₀ hΦ b s
      (center d) hU f.symm hD').symm)
  have hrays := p.numberedBoundaryRays_eq_of_range_eq q hrange
  funext j
  apply hι
  have hclass := Fan.marked_pullback_prime_eq_of_contractedBoundaryRayEmbedding_eq k₀ hΦ b s
    (center c) hA e.symm hover hD (center d) hU f.symm hover' hD' hspan
    (P.imageCycle.boundaryPrimeEquiv P.isEffectiveCartier_boundaryIdeal j)
    (Q.imageCycle.boundaryPrimeEquiv Q.isEffectiveCartier_boundaryIdeal j)
    (by simpa only [Iso.symm_hom, he, hf, numberedBoundaryRays_apply,
      boundaryRayEmbedding_def] using congrArg (fun u : ZMod n ↪ Φ.Ray ↦ u j) hrays)
  dsimp only at hclass
  rw [Iso.symm_hom, Iso.symm_hom, he, hf] at hclass
  rw [← p.marked_pullback, ← q.marked_pullback, P.picardMarking_boundaryClass,
    Q.picardMarking_boundaryClass]
  rw [← P.boundaryPrimeEmbedding_imageCycle, ← Q.boundaryPrimeEmbedding_imageCycle,
    toMul_ofMul, toMul_ofMul]
  convert hclass using 4 <;> exact congrArg LineBundleClass.primeDivisorClass
    (Subtype.ext (Scheme.IdealSheafData.coe_boundaryPrimeEmbedding _ _))

end ContractedToricFiber

namespace GeometricRealization.HasNodalToricTargetModels

variable {T₀ T₁ : Over (Spec (.of k₀))} {M : Point T₁ → MarkedSurface k₀ n B
  (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}
  {centers : Point T₁ → Multiplicative (Fin r → ℤ) →* k₀ˣ}
  {C : T₀.left.PartialMap T₁.left} [C.IsOver T₀.hom T₁.hom]

/-- Nodal models with a common Picard marking have the surviving rays of the reference
contraction at every reached target center. -/
theorem of_nodalContractions [(Φ.finiteFanScheme k₀).IsProjectiveOver k₀]
    [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k₀) ↘ S)]
    (hsep : (F).SeparatingRight)
    {c₀ : Point T₁}
    (p₀ : ContractedToricFiber b s hΦ T origin ι (centers c₀) (M c₀))
    (h₀ : p₀.IsNodalContraction) {U : Set (Point T₁)}
    (p : ∀ c ∈ U, ContractedToricFiber b s hΦ T origin ι (centers c) (M c))
    (h : ∀ c hc, (p c hc).IsNodalContraction)
    (hU : ∀ x : CenterPoint C, x ≫ C.domainTarget ∈ U) :
    HasNodalToricTargetModels (T₀ := T₀) (T₁ := T₁) (b := b) (s := s) (hΦ := hΦ)
      (toricCycle := T) (origin := origin) (ι := ι) (P := M) centers
      (Set.range p₀.boundaryRayEmbedding) C := by
  intro x
  let q := p _ (hU x)
  have hq : q.IsNodalContraction := h _ (hU x)
  refine ⟨q, hq, ?_⟩
  rw [← q.range_numberedBoundaryRays, ← p₀.range_numberedBoundaryRays,
    q.numberedBoundaryRays_eq_of_nodalContractions p₀ hq h₀ hsep]

end GeometricRealization.HasNodalToricTargetModels

end QPainleve.SignedClusterModularGroup
