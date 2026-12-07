/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Picard
public import QPainleve.Geometry.Toric.Fan.Mutation.Hirzebruch
public import QPainleve.Geometry.Toric.Fan.Mutation.Tower
public import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Hirzebruch
public import QPainleve.Geometry.Toric.Fan.Ruling.Hirzebruch
public import QPainleve.SignedClusterModularGroup.SarkisovDegree.SmoothSection

import QPainleve.Geometry.Toric.Fan.Mutation.PointTower
import QPainleve.Geometry.Toric.Fan.Mutation.Projective
import QPainleve.Geometry.Toric.Fan.Mutation.Ruling
import QPainleve.Geometry.Toric.Fan.Picard.Homaloidal
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Logarithmic Sarkisov reduction at a smooth section point

A smooth section pivot gives a regular partial composite on the specified
resolving surface. The transported resolution of the map to the plane has
the same pole ideal and fiber degree. Its total base order decreases when
the pivot order exceeds half the fiber degree. The geometric inputs are
`Fan.Ray.exists_sarkisov_decrease_of_smooth_section_center` and
`Fan.Ray.mutation_projection_poleIdeal`. This is the smooth-section case of
[Lutz's Proposition 8.11][HKL].

[HKL]: https://arxiv.org/abs/2005.05010v3#page=71
-/

public section

open AlgebraicGeometry CategoryTheory Module PointedCone
open TauCeti.AlgebraicGeometry LineBundleClass TauCeti.SymmetricAlgebra
open TauCeti.Toric

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve

variable (k₀ : Type) [Field k₀] [IsAlgClosed k₀]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  (b : Basis (Fin 2) ℤ N) (e : ℕ) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (r : Fin 4 ≃ Φ.Ray)
  (hr : (fun l ↦ (r l).primitiveGenerator) = ![b 0, b 1, -b 0, (e : ℤ) • b 0 - b 1])
  (onSection : Bool)

local notation "S" => Spec (CommRingCat.of k₀)
local notation "X[" coeff "," A "]" => Fan.finiteFanScheme coeff A
local notation "f[" A "]" => (X[k₀,A] ↘ S)
local notation "B[" A "," h "]" => Fan.toricBoundaryIdeal k₀ A (Fan.IsComplete.nonempty_cones h)
local notation "P" => Proj (homogeneousSubmodule k₀ (Fin 3 → k₀))
local notation "H" => mk (Proj.symmetricAlgebraTwistingBundle k₀ (Fin 3 → k₀) 1)
local notation "rankTwo" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "C" => Fan.hirzebruchPicardBasis k₀ b e hΦ r hr
local notation "pivotIndex" => (ite (onSection = true) (0 : Fin 4) 2)
variable (ρ : Φ.Ray)
local notation "hv" => Fan.Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Fan.Ray.hull_primitiveGenerator_mem ρ
local notation "pivot" => Fan.Ray.primitiveGenerator ρ

variable (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : k₀ˣ)

local notation "Ψ" => Φ.mutationFan b (v := pivot) hv hp hOpp
local notation "hΨ" => Iff.mpr (Φ.isRegular_mutationFan_iff b (v := pivot) hv hp hOpp) hΦ
local notation "hcΨ" => Iff.mpr (Φ.isComplete_mutationFan_iff b (v := pivot) hv hp hOpp) hc
local notation "rayEquiv" => Fan.mutationFanRayEquiv Φ b (v := pivot) hv hp hOpp
local notation "r'" => r.trans rayEquiv
local notation "e'" => (ite (onSection = true) ((e : ℤ) + 1) ((e : ℤ) - 1))
local notation "center" =>
  Fan.Ray.binomialCenter ρ k₀ rankTwo (b.detDualEquiv_self pivot)
    (Fan.Ray.surjective_detCharacter ρ b) c
local notation "sourceOpen" => Φ.mutationComplement b
  (Φ.detCharacter_nonneg_or_nonpos b hv hp hOpp) (c : k₀)
local notation "targetOpen" => Fan.mutationComplement Ψ b
  (Φ.mutationDetCharacter_nonneg_or_nonpos b hv hp hOpp) (c : k₀)
local notation "complementIso" => Φ.mutationComplementIso b (c : k₀) hv hp hOpp
local notation "μ" =>
  Scheme.PartialMap.toRationalMap (Φ.mutationPartialMap k₀ b (c : k₀) (v := pivot) hv hp hOpp)

local notation "coordinatePoint[" t "]" =>
  TauCeti.AlgebraicGeometry.projectiveLine.polynomialPoint k₀ (RingHom.id k₀) t 0
    (IsLocalRing.closedPoint k₀ : S)

local notation "ruling[" Δ "," b "," a "," r "," hr "]" =>
  Fan.characterRuling k₀ Δ (LinearMap.toAddMonoidHom (Basis.coord b 1))
    (Fan.nonneg_or_nonpos_hirzebruch_ruling_character b a r hr)

include hr in
private theorem rulingCharacter_eq_or_eq_neg (hρ : ρ = r (pivotIndex)) :
    let m := (b.coord 1).toAddMonoidHom
    let χ := (b.detDualEquiv pivot).toAddMonoidHom
    m = χ ∨ m = -χ := by
  have he : b.detDualEquiv (b 0) = b.coord 1 := b.ext fun l ↦ by
    fin_cases l <;> simp [Basis.coord_apply, b.detDualEquiv_self,
      b.detDualEquiv_apply_basis_zero_one, -Basis.detDualEquiv_apply]
  cases onSection with
  | false =>
    have hpivot : pivot = -b 0 := by
      simpa [congrFun hr 2] using
        congrArg (Fan.Ray.primitiveGenerator (Phi := Φ)) hρ
    right
    ext x
    simp [hpivot, he]
  | true =>
    have hpivot : pivot = b 0 := by
      simpa [congrFun hr 0] using
        congrArg (Fan.Ray.primitiveGenerator (Phi := Φ)) hρ
    left
    simp [hpivot, he]

variable {n : ℕ} {Y : Scheme} {T : BlowupTower X[k₀,Φ] (n + 1) Y}
  (hT : IsClosedPointTower X[k₀,Φ] T)

private theorem section_baseOrder_sum_and_bidegree (j : Fin (n + 1)) (x : Fin (n + 1) → ℤ)
    (β : ℤ) (hβ : 0 < β) (hm : ∀ l, 0 ≤ -x l) :
    let x' : Fin (1 + n) → ℤ := Fin.addCases (fun _ : Fin 1 ↦ -β - x j) (x ∘ j.succAbove)
    (∑ l, -x' l) = (∑ l, -x l) + β + 2 * x j ∧
    (β < 2 * (-x j) → hirzebruchSarkisovBidegree β.toNat (∑ l, -x' l).toNat <
      hirzebruchSarkisovBidegree β.toNat (∑ l, -x l).toNat) := by
  intro x'
  have hsum : (∑ l, -x' l) = (∑ l, -x l) + β + 2 * x j := by
    rw [Fin.sum_univ_add (a := 1), Fin.sum_univ_one, Fin.sum_univ_succAbove _ j]
    simp only [x', Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
    ring
  refine ⟨hsum, fun hhigh ↦ ?_⟩
  have hpos : 0 < ∑ l, -x l :=
    lt_of_lt_of_le (by omega : 0 < -x j)
      (Finset.single_le_sum (fun l _ ↦ hm l) (Finset.mem_univ j))
  rw [hsum, Prod.Lex.lt_iff, ofLex_hirzebruchSarkisovBidegree, ofLex_hirzebruchSarkisovBidegree]
  exact Or.inr ⟨rfl, by omega⟩

variable [(Φ.finiteFanScheme k₀).IsProjectiveOver k₀]
  (g : Y ⟶ (Proj (homogeneousSubmodule k₀ (Fin 3 → k₀)))) (hg : g ≫
    ((Proj (homogeneousSubmodule k₀ (Fin 3 → k₀))) ↘ Spec (.of k₀)) = T.toBase ≫
      (Φ.finiteFanSchemeToSpec k₀))
  (hbir : Scheme.BirationalOver g (𝟙 (Proj (homogeneousSubmodule k₀ (Fin 3 → k₀)))))

include hg hbir in
/-- A proper smooth section pivot transports a logarithmic Hirzebruch-to-plane resolution.
Mutation transports the specified tower, including infinitely near centers,
and identifies the regular composite on the original resolving surface. The
transported tower is over a projective surface, resolves the same plane map,
and carries the transported pole ideal. The fiber degree stays fixed, the reverse
order is the fiber degree minus the pivot order, and every other order retains
its relative position. A center off the pivot fiber projects to its image
under the complement isomorphism, and any first occurrence remains first.
The pivot section's strict-transform center indices are transported in order
after deleting the pivot index.
On either invariant fiber, the retained center keeps its ruling value and
its first occurrence.
The bidegree decreases when the pivot order exceeds half the fiber degree. -/
theorem exists_sarkisov_link_of_logarithmic_smooth_section
    (hρ : ρ = r (pivotIndex)) (j : Fin (n + 1))
    (hj : hT.baseCenter j = center (IsLocalRing.closedPoint k₀))
    (hfirst : ∀ l < j, hT.baseCenter l ≠ center (IsLocalRing.closedPoint k₀))
    (D : Y.IdealSheafData) :
    let : Nonempty Φ.cones := hc.nonempty_cones
    let : SmoothOfRelativeDimension 2 f[Φ] :=
      rankTwo ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec k₀ hΦ
    let : IsNoetherian X[k₀,Φ] := inferInstance
    let : IsIntegral Y := hT.isIntegral f[Φ]
    let : IsModification T.toBase := hT.isModification_of_smoothOfRelativeDimension_two f[Φ]
    let x := (T.picardMarking hT f[Φ]).symm (Additive.ofMul (pullback g H))
    let a := (C).repr x.1 0
    let β := (C).repr x.1 1
    B[Φ,hc].comap T.toBase = D * hT.ramificationIdealSheafToBase k₀ →
    let : Nonempty (Ψ).cones := (hcΨ).nonempty_cones
    let : SmoothOfRelativeDimension 2 f[Ψ] :=
      rankTwo ▸ (Ψ).smoothOfRelativeDimension_finiteFanSchemeToSpec k₀ hΨ
    let : IsNoetherian X[k₀,Ψ] := inferInstance
    X[k₀,Ψ].IsProjectiveOver k₀ ∧
    ∃ (d : Basis (Fin 2) ℤ N)
      (hr' : (fun l ↦ (r' l).primitiveGenerator) = ![d 0, d 1, -d 0, e' • d 0 - d 1])
      (Z : Scheme) (U : BlowupTower X[k₀,Ψ] (1 + n) Z) (hU : IsClosedPointTower X[k₀,Ψ] U)
        (k : Y ≅ Z),
      T.toBase.toRationalMap.comp μ = (k.hom ≫ U.toBase).toRationalMap ∧
      k.hom ≫ U.toBase ≫ f[Ψ] = T.toBase ≫ f[Φ] ∧
      (k.inv ≫ g) ≫ (P ↘ S) = U.toBase ≫ f[Ψ] ∧
      Scheme.BirationalOver (k.inv ≫ g) (𝟙 P) ∧
      B[Ψ,hcΨ].comap U.toBase = D.comap k.inv * hU.ramificationIdealSheafToBase k₀ ∧
      (∀ (l : Fin n) (hl : hT.baseCenter (j.succAbove l) ∈ sourceOpen),
        let z : (sourceOpen).toScheme := ⟨hT.baseCenter (j.succAbove l), hl⟩
        hU.baseCenter (l.natAdd 1) = (targetOpen).ι ((complementIso).hom z) ∧
          ((∀ a < j.succAbove l, hT.baseCenter a ≠ hT.baseCenter (j.succAbove l)) →
            ∀ a < l.natAdd 1, hU.baseCenter a ≠ hU.baseCenter (l.natAdd 1))) ∧
      hU.strictTransformCenterIndices ((Ψ).rayDivisorIdeal k₀ hΨ (rayEquiv ρ)) =
        (Finset.univ.filter fun l : Fin n ↦
          j.succAbove l ∈ hT.strictTransformCenterIndices (Φ.rayDivisorIdeal k₀ hΦ ρ)).map
            (Fin.natAddEmb 1) ∧
      (let q := ruling[Φ,b,e,r,hr]
       let q' := ruling[Ψ,d,e',r',hr']
       ∀ (l : Fin n) (t : Fin 2), q (hT.baseCenter (j.succAbove l)) = coordinatePoint[t] →
         q' (hU.baseCenter (l.natAdd 1)) = coordinatePoint[t] ∧
           ((∀ a < j.succAbove l, hT.baseCenter a ≠ hT.baseCenter (j.succAbove l)) →
             ∀ a < l.natAdd 1, hU.baseCenter a ≠ hU.baseCenter (l.natAdd 1))) ∧
      let C' := Fan.hirzebruchPicardBasis k₀ d e' hΨ r' hr'
      let y := (U.picardMarking hU f[Ψ]).symm (Additive.ofMul (pullback (k.inv ≫ g) H))
      (C').repr y.1 0 = a + x.2 j + (if onSection then β else 0) ∧
      (C').repr y.1 1 = β ∧
      y.2 = Fin.addCases (fun _ : Fin 1 ↦ -β - x.2 j) (x.2 ∘ j.succAbove) ∧
      (∑ l, -y.2 l) = (∑ l, -x.2 l) + β + 2 * x.2 j ∧
      (β < 2 * (-x.2 j) →
        hirzebruchSarkisovBidegree ((C').repr y.1 1).toNat (∑ l, -y.2 l).toNat <
          hirzebruchSarkisovBidegree β.toNat (∑ l, -x.2 l).toNat) := by
  intro hcones hdim hnoeth hintegral hmod x a β hD hcones' hdim' hnoeth'
  let := hcones
  let := hdim
  let := hnoeth
  let := hintegral
  let := hmod
  let := hcones'
  let := hdim'
  let := hnoeth'
  refine ⟨Fan.Ray.isProjectiveOver_mutationFan k₀ ρ b hOpp hΦ, ?_⟩
  obtain ⟨d, hd₀, hd₁, hr'⟩ :=
    Fan.Ray.mutationFan_hirzebruch_ray_generators ρ b hOpp e r hr onSection hρ
  obtain ⟨Z, U, k, hU, hk, hlink, hreverse, hcenters, hsection, hpic⟩ :=
    Fan.Ray.exists_sarkisov_decrease_of_smooth_section_center ρ b hOpp c hΦ hT j hj hfirst
  have hg' : (k.inv ≫ g) ≫ (P ↘ S) = U.toBase ≫ f[Ψ] := by
    rw [Category.assoc, hg]
    change k.inv ≫ T.toBase ≫ (X[k₀,Φ] ↘ S) = U.toBase ≫ f[Ψ]
    rw [← hk, k.inv_hom_id_assoc]
  have hbir' : Scheme.BirationalOver (k.inv ≫ g) (𝟙 P) :=
    Scheme.BirationalOver.trans (sY := g)
      ⟨.ofIso k.symm, by simp [Scheme.PartialIso.IsOver, Scheme.PartialIso.ofIso]⟩ hbir
  refine ⟨d, hr', Z, U, hU, k, hlink, hk, hg', hbir',
    ρ.mutation_projection_poleIdeal k₀ b hOpp c hT hΦ hc hU k hlink D hD,
    fun l ↦ ρ.baseCenter_of_mutation_of_mem_complement k₀ b hOpp c hT hU j l hreverse hcenters,
    hsection, ?ruling, ?_⟩
  case ruling =>
    intro q q' l t ht
    have hcoord : d.coord 1 = b.coord 1 := d.ext fun t ↦ by
      simp only [Basis.coord_apply, Basis.repr_self]
      fin_cases t <;> simp [hd₀, hd₁, apply_ite (fun z ↦ b.repr z 1)]
    have hd := congrArg LinearMap.toAddMonoidHom hcoord
    have hm := rulingCharacter_eq_or_eq_neg b e r hr onSection ρ hρ
    let hq := Fan.nonneg_or_nonpos_hirzebruch_ruling_character b e r hr
    let hq' := Fan.nonneg_or_nonpos_hirzebruch_ruling_character d e' r' hr'
    obtain ⟨z, hz, hz'⟩ := hcenters l
    have hval := ρ.mutationBlowupIso_apply_ruling_eq_coordinatePoint k₀ b hOpp c
      (b.coord 1).toAddMonoidHom hm hq (hd ▸ hq') z t (by simpa only [hz, q] using ht)
    refine ⟨?_, (ρ.baseCenter_of_mutation_of_mem_complement k₀ b hOpp c
      hT hU j l hreverse hcenters (hz ▸ hval.2)).2⟩
    simpa only [q', hd, hz'] using hval.1
  intro C' y
  obtain ⟨hF, hF'⟩ :=
    ρ.mutationFiberClasses_eq_hirzebruchPicardBasis_zero k₀ b hOpp e hΦ r hr
      onSection hρ d hd₀ hd₁ hr'
  obtain ⟨hL, -⟩ := hpic onSection a β x.2
  -- Read the pullback in the transported marking, using the two Hirzebruch basis vectors.
  let := Φ.uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k₀) hΦ
  let := (Ψ).uniqueFactorizationMonoid_stalk_finiteFanScheme (R := k₀) hΨ
  have hS : (C) 1 = Additive.ofMul (primeDivisorClass (Φ.rayBoundaryChartPoint (R := k₀) hΦ
    (r 0))) := by
    classical
    rw [Fan.hirzebruchPicardBasis_apply_one, Fan.rayChartDivisorToPicard_single, one_zsmul]
  have hS' : C' 1 =
      Additive.ofMul (primeDivisorClass ((Ψ).rayBoundaryChartPoint (R := k₀) hΨ (rayEquiv
        (r 0)))) := by
    classical
    simp only [C', Fan.hirzebruchPicardBasis_apply_one, Fan.rayChartDivisorToPicard_single,
      one_zsmul, Equiv.trans_apply]
  simp only [ρ.hirzebruch_section_ray_eq_zero b hOpp e r hr onSection hρ,
    hF, hF', ← hS, ← hS'] at hL
  have hx : a • (C) 0 + β • (C) 1 = x.1 := by
    simpa only [Fin.sum_univ_two] using (C).sum_repr x.1
  rw [hx, ← T.picardMarking_apply hT f[Φ],
    Prod.mk.eta, LinearEquiv.apply_symm_apply, toMul_ofMul, pullback_comp] at hL
  let x' : Fin (1 + n) → ℤ := Fin.addCases (fun _ : Fin 1 ↦ -β - x.2 j) (x.2 ∘ j.succAbove)
  have hx' : Function.update (Fin.append (fun _ : Fin 1 ↦ x.2 j) (x.2 ∘ j.succAbove))
      (Fin.castAdd n (0 : Fin 1)) (-β - x.2 j) = x' := by
    rw [Fin.update_append_castAdd]
    congr 1
    funext l
    rw [Subsingleton.elim l (0 : Fin 1), Function.update_self]
  simp only [Fin.append] at hx'
  rw [hx', ← U.picardMarking_apply hU f[Ψ]] at hL
  have hy := congrArg ((U.picardMarking hU f[Ψ]).symm ∘ Additive.ofMul) hL
  simp only [Function.comp_apply, ofMul_toMul, LinearEquiv.symm_apply_apply] at hy
  have hy' : y = ((a + x.2 j + (if onSection then β else 0)) • C' 0 + β • C' 1, x') := hy
  have hcoeff : (C').repr y.1 0 = a + x.2 j + (if onSection then β else 0) ∧
      (C').repr y.1 1 = β ∧ y.2 = x' := by
    rw [hy']
    simp [-Fan.hirzebruchPicardBasis_apply_zero, -Fan.hirzebruchPicardBasis_apply_one]
  obtain ⟨ha', hβ', horders'⟩ := hcoeff
  obtain ⟨hβpos, -, hm⟩ := hT.hirzebruch_resolution_degree_bounds k₀ b e hΦ hc r hr g hg hbir
  refine ⟨ha', hβ', horders', ?_⟩
  rw [hβ', horders']
  exact section_baseOrder_sum_and_bidegree j x.2 β hβpos hm

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
