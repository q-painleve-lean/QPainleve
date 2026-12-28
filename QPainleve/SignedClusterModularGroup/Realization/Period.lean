/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.Period.Surjectivity
public import QPainleve.SignedClusterModularGroup.Boundary.Restriction
public import QPainleve.SignedClusterModularGroup.Realization.MarkedComparison

import QPainleve.AlgebraicGeometry.Curves.Node.Period.Orientation

/-!
# Period transport in a marked toric presentation

The boundary period on a marked surface agrees with the toric period of its
charge class. A realized pair isomorphism therefore transports ordered boundary
periods by the marked Picard pullback and the sign on the ordered branches.

The gluing period and center variation are those of Gross, Hacking and Keel,
*Moduli of surfaces with an anti-canonical cycle*, §2.
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup Multiplicative
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Toric
open Scheme Scheme.IdealSheafData TopologicalSpace
open LineBundleClass

namespace QPainleve.SignedClusterModularGroup

variable {k₀ : Type} [Field k₀] [IsAlgClosed k₀]

local notation "S" => Spec (CommRingCat.of k₀)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]
  {r m n : ℕ} [NeZero m] [NeZero n] {L : Type} [AddCommGroup L]
  {B : LinearMap.BilinForm ℤ L}
  {b : Module.Basis (Fin 2) ℤ N} {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}

local notation "Xtor[" r "]" => Spec (CommRingCat.of (LaurentRing k₀ (Fin r)))
local notation "Dtor" => Scheme.IdealSheafData.subscheme (Fan.boundaryIdealSheaf Φ k₀)
local notation "center" c:arg => (fun j : Fin r ↦ c (ofAdd (Pi.single j 1)))
local notation "Model[" c "]" => Fan.internalBlowupTower k₀ b s (center c)
local notation "ChargeKernel" => LinearMap.ker (Fan.rayChargeMap s)
local notation "A" => Chow.intersectionBilinForm k₀ (Φ.finiteFanScheme k₀)
local notation "Qform" =>
  LinearMap.BilinForm.prod A (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ)))

variable [PrestableFamily ((Φ.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀))]
  {γ : Type*} {a : γ → ((Φ.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀)).smoothLocus}
  {T : NodalCycleNumbering a m} {origin : ZMod m}
  {ι : L →ₗ[ℤ] Additive (LineBundleClass (Φ.finiteFanScheme k₀)) × (Fin r → ℤ)}
  [(Φ.finiteFanScheme k₀).IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 ((Φ.finiteFanScheme k₀) ↘ Spec (.of k₀))]
  [LinearMap.IsPerfPair
    ((Chow.intersectionBilinForm k₀ (Φ.finiteFanScheme k₀)).prod
      (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r → ℤ))))]

local notation "aux" => (LinearEquiv.symm (Fan.boundaryOrthogonalEquivChargeKernel k₀ hΦ s Qform))
local notation "period[" c "]" => Fan.orderedBoundaryPeriod k₀ hΦ b s T (center c)
local notation "normKer[" C "]" =>
  MonoidHom.ker (pullbackHom (blowupToBase (Scheme.singularLocus k₀ C)))

variable {c d : Multiplicative (Fin r → ℤ) →* k₀ˣ} {P Q : MarkedSurface k₀ n B
  (QPainleve.CharacterTorus.scheme k₀ (Fin r →₀ ℤ))}
  (p : ContractedToricFiber (h₀ := h₀) b s hΦ T origin ι c P)
  (q : ContractedToricFiber (h₀ := h₀) b s hΦ T origin ι d Q)

namespace ContractedToricFiber

local notation "cartier" => P.isEffectiveCartier_boundaryIdeal

include p in
/-- The period of a marked class on the contracted surface is the ordered toric
period of its charge vector, with the orientation induced by the subdivision. -/
theorem orderedBoundaryPeriod_eq_boundaryPeriod
    (hgenus : ∀ v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    (z : L) (hz : P.picardMarking z ∈ P.boundaryIdeal.boundaryOrthogonal k₀)
    (x : ChargeKernel) (hx : ι z = (aux x).val) :
    period[c] (ofAdd x) =
      (cartier).boundaryPeriod hgenus P.imageCycle.endpoint_eq (ofAdd ⟨P.picardMarking z, hz⟩) := by
  let f := p.boundaryMap ≫ P.boundaryImageIso.hom
  let u := (cartier).restrictBoundaryOrthogonal hgenus (ofAdd ⟨P.picardMarking z, hz⟩)
  obtain ⟨hu, hperiod⟩ := p.isOrientedCycleSubdivision_comp_boundaryImage.period_pullback u
  have hclass : (Fan.orderedBoundaryRestriction k₀ hΦ b s (center c) (ofAdd x) : normKer[Dtor]) =
      ⟨pullback f u.val, hu⟩ := by
    apply Subtype.ext
    have hmark := congrArg (Fan.internalBlowupPicardMarking k₀ b s (center c) hΦ)
      ((p.marked_pullback z).trans hx)
    simp only [LinearEquiv.apply_symm_apply] at hmark
    have hf : f ≫ P.boundaryIdeal.subschemeι = (Model[c]).2.boundaryι ≫ p.projection := by
      simpa only [f, Category.assoc, SurfacePair.boundaryImageIso_hom_comp]
        using p.boundary_comp
    rw [Fan.coe_orderedBoundaryRestriction_eq_pullback_internalBlowupPicardMarking,
      ← hmark, toMul_ofMul]
    simp only [u, IsEffectiveCartier.restrictBoundaryOrthogonal_apply, toAdd_ofAdd]
    rw [pullback_comp f, hf, pullback_comp]
  rw [Fan.orderedBoundaryPeriod_apply, hclass, hperiod, IsEffectiveCartier.boundaryPeriod_apply]

include p in
/-- The ordered toric period in the charge coordinates of the marked boundary orthogonal. -/
theorem orderedBoundaryPeriod_eq_marked
    (hgenus : ∀ v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    {d : ZMod n → L} (hd : P.boundaryClass = d)
    (e : B.orthogonal (Submodule.span ℤ (Set.range d)) ≃ₗ[ℤ] ChargeKernel)
    (he : ∀ x : ChargeKernel, ι (e.symm x).val = (aux x).val)
    (z : B.orthogonal (Submodule.span ℤ (Set.range d))) :
    period[c] (ofAdd (e z)) = (cartier).boundaryPeriod hgenus P.imageCycle.endpoint_eq
      (ofAdd (P.boundaryOrthogonalMarking hd z)) := by
  have hz : P.picardMarking z.val ∈ P.boundaryIdeal.boundaryOrthogonal k₀ :=
    P.coe_boundaryOrthogonalMarking_apply hd z ▸ (P.boundaryOrthogonalMarking hd z).property
  rw [p.orderedBoundaryPeriod_eq_boundaryPeriod hgenus z.val hz (e z)
    (by simpa only [LinearEquiv.symm_apply_apply] using he (e z))]
  exact congrArg _ (congrArg ofAdd (Subtype.ext (P.coe_boundaryOrthogonalMarking_apply hd z).symm))

include p in
/-- Under the integral charge coordinates of a contracted toric fiber, the ordered
toric period is injective exactly when the period on its Picard orthogonal is. -/
theorem orderedBoundaryPeriod_injective_iff
    (hgenus : ∀ v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    {d : ZMod n → L} (hd : P.boundaryClass = d)
    (e : B.orthogonal (Submodule.span ℤ (Set.range d)) ≃ₗ[ℤ] ChargeKernel)
    (he : ∀ x : ChargeKernel, ι (e.symm x).val = (aux x).val) :
    Function.Injective (period[c]) ↔
      Function.Injective ((cartier).boundaryPeriod hgenus P.imageCycle.endpoint_eq) := by
  let f := (e.symm.trans (P.boundaryOrthogonalMarking hd)).toAddEquiv.toMultiplicative
  have h (x : Multiplicative ChargeKernel) :
      period[c] x =
        (cartier).boundaryPeriod hgenus P.imageCycle.endpoint_eq (f x) := by
    have h := p.orderedBoundaryPeriod_eq_marked hgenus hd e he (e.symm x.toAdd)
    rw [LinearEquiv.apply_symm_apply, ofAdd_toAdd] at h
    exact h
  rw [funext h]
  exact Function.Injective.of_comp_iff' _ f.bijective

section Pullback

variable {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
  {i' : N' →+ V'} {Φ' : Fan i'} [h₀' : Nonempty Φ'.cones]
  {m' r' : ℕ} [NeZero m'] {L' : Type} [AddCommGroup L']
  {B' : LinearMap.BilinForm ℤ L'}
  {b' : Module.Basis (Fin 2) ℤ N'} {s' : Fin r' → Φ'.Ray} {hΦ' : Φ'.IsRegular}
  [PrestableFamily ((Φ'.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀))]
  {γ' : Type*} {a' : γ' → ((Φ'.boundaryIdealSheaf k₀).subscheme ↘ Spec (.of k₀)).smoothLocus}
  {T' : NodalCycleNumbering a' m'} {origin' : ZMod m'}
  {ι' : L' →ₗ[ℤ] Additive (LineBundleClass (Φ'.finiteFanScheme k₀)) × (Fin r' → ℤ)}
  [(Φ'.finiteFanScheme k₀).IsProjectiveOver k₀]
  [SmoothOfRelativeDimension 2 ((Φ'.finiteFanScheme k₀) ↘ Spec (.of k₀))]
  [LinearMap.IsPerfPair ((Chow.intersectionBilinForm k₀ (Φ'.finiteFanScheme k₀)).prod
    (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r' → ℤ))))]

local notation "Aux'" => LinearMap.BilinForm.prod
  (Chow.intersectionBilinForm k₀ (Φ'.finiteFanScheme k₀))
  (-(dotProductBilin ℤ ℤ : LinearMap.BilinForm ℤ (Fin r' → ℤ)))
local notation "Charge'" => LinearMap.ker (Fan.rayChargeMap s')
local notation "aux'" => (LinearEquiv.symm (Fan.boundaryOrthogonalEquivChargeKernel k₀ hΦ' s' Aux'))

include p in
/-- An isomorphism of marked fibers transports the toric period of a target charge
class by its marked Picard pullback and its action on the actual boundary branches. -/
theorem orderedBoundaryPeriod_apply_of_pullback
    {Q' : MarkedSurface k₀ n B' Xtor[r']} {d' : Multiplicative (Fin r' → ℤ) →* k₀ˣ}
    (q' : ContractedToricFiber (h₀ := h₀') b' s' hΦ' T' origin' ι' d' Q')
    (gp : ∀ v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    (gq : ∀ v : irreducibleComponents (Q'.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (Q'.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    {F : Xtor[r] ⤏ Xtor[r']} {I : B'.IsometryEquiv B} {g : DihedralGroup n}
    (R : FiberRealization P Q' F I g)
    (z : L') (hz : Q'.picardMarking z ∈ Q'.boundaryIdeal.boundaryOrthogonal k₀)
    (x : Charge') (y : ChargeKernel) (hx : ι' z = (aux' x).val) (hy : ι (I z) = (aux y).val) :
    period[c] (ofAdd y) =
      (Fan.orderedBoundaryPeriod k₀ hΦ' b' s' T' (fun j ↦ d' (ofAdd (Pi.single j 1))) (ofAdd x)) ^
        (cycleOrientationSign g : ℤ) := by
  let e := SurfacePair.imagePairIso R.iso
  let η := cycleOrientationSign g
  let swap := decide (η = -1)
  have hg : e.boundaryCycleAction P.imageCycle Q'.imageCycle = g :=
    (NumberedSurfacePair.imagePairIso_boundaryAction R.iso).trans R.boundaryAction_eq
  have horder := e.branchOrder_boundaryCycleAction P.imageCycle Q'.imageCycle
  rw [hg] at horder
  obtain ⟨hs, hperiod⟩ := (cartier).boundaryPeriod_pullback gp P.imageCycle.endpoint_eq
    Q'.isEffectiveCartier_boundaryIdeal gq Q'.imageCycle.endpoint_eq
      (SurfacePair.surfaceIso R.iso).hom e
    (SurfacePair.imagePairIso_hom_comp R.iso).symm swap
    (by simpa only [swap, η, decide_eq_true_eq] using horder) (ofAdd ⟨Q'.picardMarking z, hz⟩)
  simp only [toAdd_ofAdd, Subtype.coe_mk] at hs hperiod
  have hs' : P.picardMarking (I z) ∈ P.boundaryIdeal.boundaryOrthogonal k₀ := R.picard_eq z ▸ hs
  have hclass :
      (⟨Additive.ofMul
        (pullback (SurfacePair.surfaceIso R.iso).hom (Q'.picardMarking z).toMul), hs⟩ :
          P.boundaryIdeal.boundaryOrthogonal k₀) = ⟨P.picardMarking (I z), hs'⟩ :=
    Subtype.ext (R.picard_eq z).symm
  rw [hclass] at hperiod
  rw [p.orderedBoundaryPeriod_eq_boundaryPeriod gp (I z) hs' y hy,
    q'.orderedBoundaryPeriod_eq_boundaryPeriod gq z hz x hx]
  rcases Int.units_eq_one_or η with h | h
  · have hne : (1 : ℤˣ) ≠ -1 := by decide
    simpa only [swap, h, hne, decide_false, Bool.false_eq_true, ite_false, Units.val_one,
      η, zpow_one] using hperiod
  · simpa only [swap, h, decide_true, ite_true, Units.val_neg, Units.val_one, η, zpow_neg_one]
      using hperiod

end Pullback

include p q in
open SignedBoundaryIsometryGroup in
/-- Compatible ordered periods give equality on the common marked orthogonal.
The signed restriction already incorporates the orientation of the boundary. -/
theorem boundaryPeriod_eq_of_orderedBoundaryPeriod_eq
    (gp : ∀ v : irreducibleComponents (P.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (P.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    (gq : ∀ v : irreducibleComponents (Q.boundaryIdeal.subscheme.singularLocus k₀).blowup,
      (Q.boundaryIdeal.subscheme.blowupComponent (K := k₀) v).toScheme.genus k₀ = 0)
    {D : ZMod n → L} (hP : P.boundaryClass = D) (hQ : Q.boundaryClass = D)
    (e : B.orthogonal (Submodule.span ℤ (Set.range D)) ≃ₗ[ℤ] ChargeKernel)
    (he : ∀ x, ι (e.symm x).val = (aux x).val)
    (g : signedBoundaryIsometryGroup B D)
    (h : ∀ x : ChargeKernel, period[d] (ofAdd x) =
      period[c] (ofAdd (e ((signedOrthogonalRestriction B D g).val (e.symm x)))))
    (x : B.orthogonal (Submodule.span ℤ (Set.range D))) :
    Q.isEffectiveCartier_boundaryIdeal.boundaryPeriod gq Q.imageCycle.endpoint_eq
      (ofAdd (Q.boundaryOrthogonalMarking hQ x)) =
    (cartier).boundaryPeriod gp P.imageCycle.endpoint_eq
      (ofAdd (P.boundaryOrthogonalMarking hP ((signedOrthogonalRestriction B D g).val x))) := by
  rw [← q.orderedBoundaryPeriod_eq_marked gq hQ e he,
    ← p.orderedBoundaryPeriod_eq_marked gp hP e he, h, LinearEquiv.symm_apply_apply]

end ContractedToricFiber

end QPainleve.SignedClusterModularGroup
