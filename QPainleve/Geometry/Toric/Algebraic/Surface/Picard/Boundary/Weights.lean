/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Boundary.SelfIntersection
public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Orthogonal
public import QPainleve.Geometry.Toric.Algebraic.Surface.Subdivision.Projective

import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.Boundary.Degree
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.WeightedBoundary

/-!
# Positive boundary weights from a nodal toric presentation

The total transform of an effective Cartier boundary may be nonreduced. Its
multiplicities along the strict toric boundary are positive. When the original
class has degree zero along the boundary, the charges record these exact
multiplicities at all internal centers. The toric intersection formula gives
the null-weight recurrence, with one correction for each repeated label.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry LineBundleClass
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable (k : Type) [Field k] {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} {n : ℕ}

-- Charge coordinates use the along-boundary presentation, while the divisor formula
-- uses the internal blowup marking. Compare their Picard homomorphisms via the tower equality.
private theorem picardHom_of_transport_presentation {X Y : Scheme}
    {U W : Σ Z, WithBoundary (Φ.boundaryIdealSheaf k).subschemeι n Z} (h : U = W)
    (f : Y ≅ U.1) (g : Y ⟶ X) (L : LineBundleClass X)
    (x : Additive (LineBundleClass (Φ.finiteFanScheme k)) × (Fin n → ℤ))
    (hx : (W.2.toTower.picardHom x).toMul =
      pullback ((f ≪≫ eqToIso (congrArg Sigma.fst h)).inv ≫ g) L) :
    Additive.ofMul (pullback (f.inv ≫ g) L) = U.2.toTower.picardHom x := by
  subst W
  simpa only [eqToIso_refl, Iso.trans_refl, ofMul_toMul] using
    (congrArg Additive.ofMul hx).symm

variable [IsAlgClosed k]
  (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)

variable {c : Fin n → kˣ}
  {X Y : Scheme} [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ (Spec (.of k)))]
  [LinearMap.IsPerfPair (Chow.intersectionBilinForm k X)]
  {D : X.IdealSheafData} {d : ℕ} {T : TauCeti.AlgebraicGeometry.BlowupTower X d Y}
  (hT : IsNodalBoundaryTower D (X ↘ (Spec (.of k))) (𝟙 X) T)

section

variable [Nonempty Φ.cones] [(Φ.finiteFanScheme k).IsProjectiveOver k]
  {a : Y ≅ (internalBlowupTower k b s c).1}
  (ha : a.inv ≫ T.toBase ≫ (X ↘ (Spec (.of k))) =
    (internalBlowupTower k b s c).2.toTower.toBase ≫
      ((Φ.finiteFanScheme k) ↘ (Spec (.of k))))
  (hb : ((D.comap T.toBase).comap a.inv).support =
    (internalBlowupTower k b s c).2.boundaryι.ker.support)

include hΦ hT ha hb in
/-- The pullback of a boundary class with total support equal to the marked toric boundary
has strictly positive ray weights. On each labeled ray its weight is the charge coordinate. -/
theorem exists_positive_boundary_weights_of_total_pullback
    (hCart : D.IsEffectiveCartier) (z : D.boundaryOrthogonal k)
    (hz : z.val = Additive.ofMul (LineBundleClass.mk hCart.toInvertibleSheaf)⁻¹) :
    let h := internalBlowupTower_eq_alongBoundary k b s c
    let a' := a ≪≫ eqToIso (congrArg Sigma.fst h)
    let hp := transport_boundaryPresentation k h.symm a ha hb
    let v := markedBoundaryChargeEquiv k hΦ b s hT a' hp.1 hp.2 z
    ∃ w : Φ.Ray → ℤ, (∀ ρ, 0 < w ρ) ∧ (∀ j, w (s j) = v.val j) ∧
      (internalBlowupPicardMarking k b s c hΦ).symm
        (Additive.ofMul (pullback (a.inv ≫ T.toBase) z.val.toMul)) =
        markedBoundaryMap k hΦ s w := by
  let : IsIntegral (internalBlowupTower k b s c).1 := isIntegral_internalBlowupTower k b s c hΦ
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let : IsIntegral Y := hT.isClosedPointTower.isIntegral (X ↘ Spec (.of k))
  let hU := T.isEffectiveCartier_comap_toBase hCart
  let hPull := hU.comap_of_isDominant a.inv
  have hm : (internalBlowupPicardMarking k b s c hΦ).symm
        (Additive.ofMul (pullback (a.inv ≫ T.toBase) z.val.toMul)) =
      markedBoundaryMap k hΦ s (internalBlowupRayMultiplicity k hΦ b s c hPull) := by
    rw [hz, toMul_ofMul, ← pullback_comp, pullback_inv,
      hCart.pullback_mk_toInvertibleSheaf hU, pullback_inv,
      hU.pullback_mk_toInvertibleSheaf hPull]
    exact internalBlowupPicardMarking_symm_ofMul_inv_toInvertibleSheaf k hΦ b s c hPull hb.le
  refine ⟨_, fun ρ ↦ ?_, fun j ↦ ?_, hm⟩
  · rw [internalBlowupRayMultiplicity_pos_iff, hb]
    exact (mem_boundaryPrimes.mp
      (internalBlowupBoundaryPrimeEquiv k hΦ b s c ρ).property).1
  · have hh := internalBlowupPicardMarking_symm_pullback_snd_eq_neg_charge k hΦ b s hT ha hb z
    rw [hm, markedBoundaryMap_apply] at hh
    exact neg_injective (congrFun hh j)

end

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))
local notation "m" =>
  (fun j ↦ LinearMap.toAddMonoidHom (Module.Basis.detDualEquiv b (Ray.primitiveGenerator (s j))))
local notation "hm" => (fun j ↦ Module.Basis.detDualEquiv_self b (Ray.primitiveGenerator (s j)))
local notation "hprim" => (fun j ↦ Ray.surjective_detCharacter (s j) b)
local notation "J[" c "]" => (fun j ↦ Ray.internalCenter k b (s j) (c j))
local notation "hJ[" c "]" => (fun j ↦ Ray.internalCenter_val k b (s j) (c j))
local notation "fZ" => (Fan.finiteFanScheme k Φ ↘ Spec (CommRingCat.of k))

include hΦ hT in
open Classical in
/-- The total boundary has positive weights solving the strict intersection recurrence.
Every label on a ray contributes once, including labels with the same center. -/
theorem exists_positive_boundary_weights_recurrence (hc : Φ.IsComplete) :
    letI : Nonempty Φ.cones := hc.nonempty_cones
    letI : (Φ.finiteFanScheme k).IsProjectiveOver k :=
      Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
    ∀ {a : Y ≅ (internalBlowupTower k b s c).1}
    (ha : a.inv ≫ T.toBase ≫ (X ↘ (Spec (.of k))) =
      (internalBlowupTower k b s c).2.toTower.toBase ≫
        ((Φ.finiteFanScheme k) ↘ (Spec (.of k))))
    (hb : ((D.comap T.toBase).comap a.inv).support =
      (internalBlowupTower k b s c).2.boundaryι.ker.support)
    (hCart : D.IsEffectiveCartier) (z : D.boundaryOrthogonal k)
    (_ : z.val = Additive.ofMul (LineBundleClass.mk hCart.toInvertibleSheaf)⁻¹)
    {r : ℕ} (u : ZMod r ≃ Φ.Ray)
    (_ : ∀ j, b.detDualEquiv (u j).primitiveGenerator (u (j + 1)).primitiveGenerator = 1 ∧
      ∃ σ : Φ.cones, (u j).toCone ≤ σ ∧ (u (j + 1)).toCone ≤ σ),
    let h := internalBlowupTower_eq_alongBoundary k b s c
    let a' := a ≪≫ eqToIso (congrArg Sigma.fst h)
    let hp := transport_boundaryPresentation k h.symm a ha hb
    let v := markedBoundaryChargeEquiv k hΦ b s hT a' hp.1 hp.2 z
    ∃ w : Φ.Ray → ℤ, (∀ ρ, 0 < w ρ) ∧ (∀ j, w (s j) = v.val j) ∧
      ∀ l, w (u (l - 1)) + (Φ.rayBoundarySelfIntersection k hΦ (u l) -
        ↑(Finset.univ.filter fun j ↦ s j = u l).card) * w (u l) + w (u (l + 1)) = 0 := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  let : (Φ.finiteFanScheme k).IsProjectiveOver k :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete k hΦ hc b
  intro a ha hb hCart z hz r u hu
  let : SmoothOfRelativeDimension 2 fZ := by
    rw [Φ.finiteFanScheme_over k]
    exact rankTwo ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  let h := internalBlowupTower_eq_alongBoundary k b s c
  let a' := a ≪≫ eqToIso (congrArg Sigma.fst h)
  let hp := transport_boundaryPresentation k h.symm a ha hb
  let χ := markedBoundaryChargeEquiv k hΦ b s hT a' hp.1 hp.2
  obtain ⟨w, hw, hlabel, hmark⟩ :=
    exists_positive_boundary_weights_of_total_pullback k hΦ b s hT ha hb hCart z hz
  obtain ⟨H, hH, hdeg⟩ := exists_picardBoundaryOrthogonalEquivChargeKernel_symm_marking k
    hΦ rankTwo s m hm hprim c (J[c]) (hJ[c]) hT a' hp.1 hp.2 (χ z)
  rw [← coe_markedBoundaryChargeEquiv_symm k hΦ b s hT a' hp.1 hp.2,
    LinearEquiv.symm_apply_apply] at hH
  let P := internalBlowupPicardMarking k b s c hΦ
  have he : markedBoundaryMap k hΦ s w = (H, -(χ z : Fin n → ℤ)) := by
    rw [← hmark]
    apply P.injective
    rw [LinearEquiv.apply_symm_apply, internalBlowupPicardMarking_apply]
    exact picardHom_of_transport_presentation k h a T.toBase z.val.toMul _ hH
  refine ⟨w, hw, hlabel, fun l ↦ ?_⟩
  rw [← markedBoundaryMap_single_pairing_markedBoundaryMap k hΦ hc b u s hu,
    markedBoundaryMap_single_pairing, he, Chow.intersectionBilinForm_apply]
  have htest := (hdeg H).mpr rfl (Pi.single (u l) 1)
  simp only [htest, Pi.single_apply, Finset.sum_filter, ite_mul, one_mul, zero_mul,
    Pi.neg_apply, Finset.sum_neg_distrib]
  simp

end TauCeti.Toric.Fan
