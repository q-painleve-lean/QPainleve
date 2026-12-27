/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
public import QPainleve.Geometry.Toric.Fan.Picard.Orthogonal
public import QPainleve.Geometry.Toric.Fan.Picard.Norm.Relation
public import QPainleve.Geometry.Toric.Fan.Rationality
public import QPainleve.Geometry.Toric.Fan.Subdivision.Projective

import QPainleve.LinearAlgebra.BilinearForm.Radical.Basic
import QPainleve.SignedClusterModularGroup.BoundaryCycle
import TauCeti.LinearAlgebra.QuadraticForm.Radical

/-!
# The primitive relation marked by a boundary cycle

We transport the intersection radical via the exceptional-charge coordinates.
The prescribed positive cyclic order computes the negative Picard square
as an angular relation norm. The charge kernel is saturated, so primitivity
also holds in the ambient module of label coordinates.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.BlowupTower
open TauCeti.AlgebraicGeometry LineBundleClass TopologicalSpace
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable (F : Type) [Field F] [IsAlgClosed F]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [Nonempty Φ.cones] {n : ℕ}
  (hΦ : Φ.IsRegular) (b : Module.Basis (Fin 2) ℤ N) (hc : Φ.IsComplete)

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))
local notation "hproj" => Φ.isProjectiveOver_finiteFanScheme_of_isComplete F hΦ hc b

variable (s : Fin n → Φ.Ray) (m : Fin n → N →+ ℤ)
  (hm : ∀ j, m j (s j).primitiveGenerator = 0) (hprim : ∀ j, Function.Surjective (m j))
  (c : Fin n → Fˣ)
  (J : Fin n →
    {I : (Φ.boundaryIdealSheaf F).subscheme.IdealSheafData // I.IsEffectiveCartier})
  (hJ : ∀ j, (J j).val = ((s j).binomialCenterOnBoundary F
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)) (hm j) (hprim j) (c j)).ker)
  {X Y : Scheme} [X.Over (Spec (.of F))] [X.IsProjectiveOver F]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of F))]
  {D : X.IdealSheafData} {d : ℕ} {T : TauCeti.AlgebraicGeometry.BlowupTower X d Y}
  (hT : IsNodalBoundaryTower D (X ↘ Spec (.of F)) (𝟙 X) T)
  (e : Y ≅ (alongBoundary (Φ.boundaryIdealSheaf F).subschemeι J).1)
  (he : e.inv ≫ T.toBase ≫ (X ↘ Spec (.of F)) =
    (alongBoundary (Φ.boundaryIdealSheaf F).subschemeι J).2.toTower.toBase ≫
      ((Φ.finiteFanScheme F) ↘ Spec (.of F)))
  (hD : ((D.comap T.toBase).comap e.inv).support =
    (alongBoundary (Φ.boundaryIdealSheaf F).subschemeι J).2.boundaryι.ker.support)

local notation "Pic(" S ")" => Additive (LineBundleClass S)
local notation "A" => Chow.intersectionBilinForm F X
local notation "fX" => (X ↘ Spec (CommRingCat.of F))

local notation "M" =>
  Scheme.Opens.primeDivisorSpanCompl (Closeds.compl (Scheme.IdealSheafData.support D))
local notation "v" => rayChargeMap s
local notation "q" =>
  picardBoundaryOrthogonalEquivChargeKernel F hΦ rankTwo s m hm hprim c J hJ hT e he hD

open QPainleve.Toric

local notation "a" => (Ray.primitiveGenerator (Phi := Φ) ∘ s)
local notation "K" => LinearMap.ker (Fintype.linearCombination ℤ a)

variable [IsIntegral X]

local notation "fZ" => ((Φ.finiteFanScheme F) ↘ Spec (CommRingCat.of F))
local notation "smoothZ" =>
  cast (congrArg (fun d ↦ SmoothOfRelativeDimension d fZ) rankTwo)
    (Eq.mpr (congrArg (SmoothOfRelativeDimension _) (Φ.finiteFanScheme_over F))
      (hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec F))
local notation "hRat" =>
  IsClosedPointTower.isRationalOver_of_common_resolution
    (isClosedPointTower_alongBoundary_binomialCenters F rankTwo s m hm hprim c J hJ)
    (IsPointTowerWith.isClosedPointTower hT) (s := fZ) (t := fX) e he

include hΦ b hc hJ hT he hD in
/-- The diagonal of the transported charge pairing is the negative of the relation
norm in the chosen orientation. A compatible numbering of all rays exists even if
the labeled rays do not meet every cone. -/
theorem chargeKernelIntersectionForm_eq_neg_relationNorm
    (y : (v).ker) :
    let : SmoothOfRelativeDimension 2 fZ := smoothZ
    let : Scheme.IsRationalOver fX := hRat
    let : LinearMap.IsPerfPair A := Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F X
    let : (Φ.finiteFanScheme F).IsProjectiveOver F := hproj
    chargeKernelIntersectionForm F hΦ rankTwo s m hm hprim c J hJ hT e he hD y y =
      -relationNorm b a ⟨y.val, by rw [← rayChargeMap_eq_linearCombination]; exact y.property⟩ := by
  intro hSmooth hRational hPair hProjective
  obtain ⟨n, hn, u, hu⟩ := exists_cyclicRayNumbering b hΦ hc
  rw [chargeKernelIntersectionForm_eq_internal F hΦ rankTwo s m hm hprim c J hJ hT e he hD y y]
  let := isPerfPair_internal_markedForm F hΦ rankTwo s m hm hprim c J hJ hT e he
  exact boundaryOrthogonalEquivChargeKernel_symm_norm F b hΦ hc u hu s y

variable {k : ℕ} [NeZero k] (C : ZMod k → Pic(X))
  (hGram : ∀ j l : ZMod k, Chow.intersectionBilinForm F X (C j) (C l) =
    (-2 : ℤ) * (if j = l then 1 else 0) +
      (if l = j + 1 then 1 else 0) + (if l = j - 1 then 1 else 0))

local notation "δ" => ∑ j, C j

include hΦ b hc hJ hT he hD hGram in
/-- The polar radical of the relation norm is the primitive integral line
marked by the total boundary of the cycle. Rationality of the integral surface
follows from its common resolution with the toric model. -/
theorem exists_primitive_radical_relation_of_cycle
    (hspan : let : Smooth fX := SmoothOfRelativeDimension.smooth 2 fX
      let : IsNoetherian X := isNoetherian_of_finiteType fX
      let := (fX).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
      M = Submodule.span ℤ (Set.range C))
    (hδ : TauCeti.IsPrimitive δ) :
    ∃ d : K, TauCeti.IsPrimitive d.val ∧ (relationNorm b a).radical = ℤ ∙ d ∧
      (let : Smooth fX := SmoothOfRelativeDimension.smooth 2 fX
       let : IsNoetherian X := isNoetherian_of_finiteType fX
       let := (fX).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
       let : SmoothOfRelativeDimension 2 fZ := smoothZ
       let : Scheme.IsRationalOver fX := hRat
       let : LinearMap.IsPerfPair A := Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F X
       let : (Φ.finiteFanScheme F).IsProjectiveOver F := hproj
       ∃ z : (A).orthogonal M, z.val = δ ∧ (q z).val = d.val) := by
  let : Smooth fX := SmoothOfRelativeDimension.smooth 2 fX
  let : IsNoetherian X := isNoetherian_of_finiteType fX
  let := (fX).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  let : SmoothOfRelativeDimension 2 fZ := smoothZ
  let : Scheme.IsRationalOver fX := hRat
  let : Module.Finite ℤ (Pic(X)) := X.finite_picard_of_isRationalOver F
  let hperfect : LinearMap.IsPerfPair A :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver F X
  let j : (v).ker ≃ₗ[ℤ] K :=
    LinearEquiv.ofEq _ _ (congrArg LinearMap.ker (rayChargeMap_eq_linearCombination s))
  let : (Φ.finiteFanScheme F).IsProjectiveOver F := hproj
  let p := (q).trans j
  have hnorm (x : K) :
      (-relationNorm b a) x = A (p.symm x).val (p.symm x).val := by
    let y := j.symm x
    have hh := chargeKernelIntersectionForm_eq_neg_relationNorm
      F hΦ b hc s m hm hprim c J hJ hT e he hD y
    dsimp only at hh
    rw [chargeKernelIntersectionForm_apply] at hh
    exact hh.symm
  have hB := Chow.isSymm_intersectionBilinForm F X
  have hrad : M ⊓ (A).orthogonal M = ℤ ∙ δ := by
    rw [hspan]
    exact QPainleve.BoundaryCycle.span_inf_orthogonal hGram hB
  obtain ⟨d, hd, hp, hr⟩ :=
    LinearMap.BilinForm.radical_eq_span_of_orthogonal_marking hperfect.separatingLeft hrad
      (hB.restrict _) hδ p hnorm
  rw [QuadraticMap.radical_neg] at hr
  refine ⟨d, ?_, hr, p.symm d, hd, ?_⟩
  · let : Module.IsTorsionFree ℤ N := b.isTorsionFree
    let : HasUniqueDiv N := .of_isTorsionFree ℤ N
    apply hp.map_of_saturated (f := (K).subtype.toAddMonoidHom) Subtype.val_injective
    rw [← LinearMap.range_toAddSubgroup, Submodule.range_subtype, LinearMap.ker_toAddSubgroup]
    exact AddSubmonoid.ker_saturated _
  · exact congrArg Subtype.val (p.apply_symm_apply d)

end TauCeti.Toric.Fan
