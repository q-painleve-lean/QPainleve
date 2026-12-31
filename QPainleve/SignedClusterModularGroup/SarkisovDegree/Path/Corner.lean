/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.StrictTransform.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Picard
public import QPainleve.Geometry.Toric.Algebraic.Surface.Logarithmic.Factorization.Basic
public import QPainleve.Geometry.Toric.Algebraic.Surface.Ruling.Hirzebruch.Basic
public import QPainleve.SignedClusterModularGroup.SarkisovDegree.Corner

import QPainleve.Geometry.Toric.Algebraic.BaseChange.Boundary.RayDivisor
import QPainleve.AlgebraicGeometry.Blowup.Tower.PlaneResolution
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.CoordinateBoundary
import QPainleve.Geometry.Toric.Algebraic.Surface.Hirzebruch.Incidence
import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.FiberDegree
import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.Descent
import QPainleve.SignedClusterModularGroup.SarkisovDegree.Pivots

/-!
# Resolved Sarkisov path at a Hirzebruch corner

The first blowup above a specified toric corner determines two successive
links on the original resolution, a star subdivision and a reverse star
subdivision. The endpoint is a projective Hirzebruch surface. Its point tower
resolves the given plane map with the same fiber degree. A high pivot order
gives a smaller total base order. This is the toric corner case of [Lutz's Proposition 8.11][HKL].

[HKL]: https://arxiv.org/pdf/2005.05010v3#page=72
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Module PointedCone
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData
open TauCeti.SymmetricAlgebra TauCeti.Toric

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

open QPainleve

variable (k₀ : Type) [Field k₀] [IsAlgClosed k₀]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

local notation "S" => Spec (CommRingCat.of k₀)
local notation "X[" coeff "," Δ "]" => Fan.finiteFanScheme coeff Δ
local notation "f[" Δ "]" => (X[k₀,Δ] ↘ S)
local notation "B[" Δ "]" => Fan.boundaryIdealSheaf Δ k₀
local notation "rankTwo(" b ")" => Eq.trans (finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "P" => Proj (homogeneousSubmodule k₀ (Fin 3 → k₀))
local notation "H" => mk (Proj.symmetricAlgebraTwistingBundle k₀ (Fin 3 → k₀) 1)
local notation "L[" D "]" => Fan.LogarithmicProjection k₀ i D
local notation "pt" => IsLocalRing.closedPoint k₀
local notation "center[" b "," ρ "," c "]" =>
  Fan.Ray.binomialCenter ρ k₀ rankTwo(b)
    (Module.Basis.detDualEquiv_self b (Fan.Ray.primitiveGenerator ρ))
    (Fan.Ray.surjective_detCharacter ρ b) c pt
local notation "coordinates(" U "," hU "," g "," s ")" =>
  LinearEquiv.symm (BlowupTower.picardMarking U hU s) (Additive.ofMul (pullback g H))

omit [IsAlgClosed k₀] in
private theorem corner_coordinates_of_pullback_eq {Ψ : Fan i} {n : ℕ} {Y Z : Scheme}
    {U : BlowupTower X[k₀,Ψ] (1 + n) Z} [Nonempty Ψ.cones] [SmoothOfRelativeDimension 2 f[Ψ]]
    [IsNoetherian X[k₀,Ψ]] (hU : IsClosedPointTower X[k₀,Ψ] U)
    (C' : Basis (Fin 2) ℤ (Additive (LineBundleClass X[k₀,Ψ])))
    (k : Y ≅ Z) (g : Y ⟶ P) (a β : ℤ) (x : Fin (n + 1) → ℤ) (j : Fin (n + 1))
    (hclass : pullback k.hom (U.picardHom
      ((a + β + x j) • C' 0 + β • C' 1,
        Fin.append (fun _ : Fin 1 ↦ -β - x j) (x ∘ j.succAbove))).toMul = pullback g H) :
    let y := coordinates(U,hU,k.inv ≫ g,f[Ψ])
    C'.repr y.1 0 = a + β + x j ∧ C'.repr y.1 1 = β ∧
      y.2 = Fin.append (fun _ : Fin 1 ↦ -β - x j) (x ∘ j.succAbove) := by
  let x' := Fin.append (fun _ : Fin 1 ↦ -β - x j) (x ∘ j.succAbove)
  have hcancel := congrArg (pullback k.inv) hclass
  rw [pullback_comp, Iso.inv_hom_id, pullback_id, pullback_comp] at hcancel
  have hy : coordinates(U,hU,k.inv ≫ g,f[Ψ]) = ((a + β + x j) • C' 0 + β • C' 1, x') := by
    rw [LinearEquiv.symm_apply_eq, U.picardMarking_apply hU f[Ψ], ← hcancel, ofMul_toMul]
  dsimp only
  rw [hy]
  simp [x']

variable (b : Basis (Fin 2) ℤ N) (e : ℤ) (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
  (r : Fin 4 ≃ Φ.Ray)
  (hr : (fun l ↦ (r l).primitiveGenerator) = ![b 0, b 1, -b 0, e • b 0 - b 1])

local notation "C" => Fan.hirzebruchPicardBasis k₀ b e hΦ r hr
local notation "ruling[" b "," e "," r "," hr "]" =>
  Fan.characterRuling k₀ _ (LinearMap.toAddMonoidHom (Basis.coord b 1))
    (Fan.nonneg_or_nonpos_hirzebruch_ruling_character b e r hr)

variable {n : ℕ} {Y : Scheme} {T : BlowupTower X[k₀,Φ] (n + 1) Y}
  (hT : IsClosedPointTower X[k₀,Φ] T)
  (g : Y ⟶ (Proj (homogeneousSubmodule k₀ (Fin 3 → k₀)))) (hg : g ≫
    ((Proj (homogeneousSubmodule k₀ (Fin 3 → k₀))) ↘ Spec (.of k₀)) = T.toBase ≫
      (Φ.finiteFanSchemeToSpec k₀))
  (hbir : Scheme.BirationalOver g (𝟙 (Proj (homogeneousSubmodule k₀ (Fin 3 → k₀)))))

include hc hg in
private theorem corner_bidegree_comparison
    [X[k₀,Φ].IsProjectiveOver k₀] [Nonempty Φ.cones] [SmoothOfRelativeDimension 2 f[Φ]]
    [IsNoetherian X[k₀,Φ]] {Ψ : Fan i} [Nonempty Ψ.cones]
    [SmoothOfRelativeDimension 2 f[Ψ]] [IsNoetherian X[k₀,Ψ]]
    {Z : Scheme} {U : BlowupTower X[k₀,Ψ] (1 + n) Z} (hU : IsClosedPointTower X[k₀,Ψ] U)
    (C' : Basis (Fin 2) ℤ (Additive (LineBundleClass X[k₀,Ψ]))) (k : Y ≅ Z) (j : Fin (n + 1)) :
    let x := coordinates(T,hT,g,f[Φ])
    let a := (C).repr x.1 0
    let β := (C).repr x.1 1
    let x' := Fin.append (fun _ : Fin 1 ↦ -β - x.2 j) (x.2 ∘ j.succAbove)
    (pullback k.hom (U.picardHom ((a + β + x.2 j) • C' 0 + β • C' 1, x')).toMul =
        (T.picardHom (a • C 0 + β • C 1, x.2)).toMul) →
    ((∑ l, -x' l) = (∑ l, -x.2 l) + β + 2 * x.2 j) →
    ((∀ l, 0 ≤ -x.2 l) → -x.2 j ≤ β → β < 2 * (-x.2 j) →
      hirzebruchSarkisovBidegree β.toNat (∑ l, -x' l).toNat <
        hirzebruchSarkisovBidegree β.toNat (∑ l, -x.2 l).toNat) →
    let y := coordinates(U,hU,k.inv ≫ g,f[Ψ])
    let β' := C'.repr y.1 1
    C'.repr y.1 0 = a + β + x.2 j ∧ β' = β ∧ y.2 = x' ∧
    (∑ l, -y.2 l) = (∑ l, -x.2 l) + β + 2 * x.2 j ∧
    (β < 2 * (-x.2 j) →
      hirzebruchSarkisovBidegree β'.toNat (∑ l, -y.2 l).toNat <
        hirzebruchSarkisovBidegree β.toNat (∑ l, -x.2 l).toNat) := by
  intro x a β x' hclass hsum hlt y β'
  have hsum_repr : a • C 0 + β • C 1 = x.1 := by
    simpa only [Fin.sum_univ_two] using (C).sum_repr x.1
  have hsrc : (T.picardHom x).toMul = pullback g H := by
    rw [← T.picardMarking_apply hT f[Φ], LinearEquiv.apply_symm_apply, toMul_ofMul]
  rw [hsum_repr, Prod.mk.eta, hsrc] at hclass
  have hcoeff : C'.repr y.1 0 = a + β + x.2 j ∧ β' = β ∧ y.2 = x' :=
    corner_coordinates_of_pullback_eq k₀ hU C' k g a β x.2 j hclass
  obtain ⟨ha', hβ', hy⟩ := hcoeff
  refine ⟨ha', hβ', hy, hy.symm ▸ hsum, fun hhigh ↦ ?_⟩
  obtain ⟨_, J, -, -, -, -, -, horders⟩ := hT.exists_moving_base_ideal_of_plane_resolution g hg
  have hnonneg (l : Fin (n + 1)) : 0 ≤ -x.2 l := by
    rw [horders l]
    exact Int.natCast_nonneg _
  have hbound := hT.base_order_le_hirzebruch_fiber_degree k₀ b e hΦ r hr hc g hg j
  rw [hβ', hy]
  exact hlt hnonneg hbound hhigh

include hc hg in
private theorem retained_orders_of_toric_corner_pivot
    [X[k₀,Φ].IsProjectiveOver k₀] [Nonempty Φ.cones] [SmoothOfRelativeDimension 2 f[Φ]]
    [IsNoetherian X[k₀,Φ]] {Ψ : Fan i} {Z : Scheme} {U : BlowupTower X[k₀,Ψ] (1 + n) Z}
    (hU : IsClosedPointTower X[k₀,Ψ] U) (σ : Φ.cones) (hσ : σ.val = hull ℝ (Set.range (i ∘ b)))
    (j : Fin (n + 1)) (hj : hT.baseCenter j = (Φ.distinguishedSection (R := k₀) σ) pt)
    (q : X[k₀,Ψ] ⟶ projectiveLine k₀) (y : Fin (1 + n) → ℤ)
    (hOrders : y = Fin.append (fun _ : Fin 1 ↦ -(C).repr (coordinates(T,hT,g,f[Φ])).1 1 -
      (coordinates(T,hT,g,f[Φ])).2 j) ((coordinates(T,hT,g,f[Φ])).2 ∘ j.succAbove))
    (hRuling : ∀ l : Fin (1 + n), q (hU.baseCenter l) = ruling[b,e,r,hr]
      (Fin.addCases (fun _ : Fin 1 ↦ hT.baseCenter j) (hT.baseCenter ∘ j.succAbove) l))
    (hFirst : ∀ l : Fin n, hT.baseCenter (j.succAbove l) ≠ hT.baseCenter j →
      hU.baseCenter (l.natAdd 1) ≠ hU.baseCenter 0 →
      (∀ k < j.succAbove l, hT.baseCenter k ≠ hT.baseCenter (j.succAbove l)) →
      ∀ k < l.natAdd 1, hU.baseCenter k ≠ hU.baseCenter (l.natAdd 1)) :
    let x := coordinates(T,hT,g,f[Φ])
    let f := ruling[b,e,r,hr]
    ∀ l : Fin n, hT.baseCenter (j.succAbove l) ≠ hT.baseCenter j →
      (∀ k < j.succAbove l, hT.baseCenter k ≠ hT.baseCenter (j.succAbove l)) →
      ∃ k : Fin (1 + n), (∀ a < k, hU.baseCenter a ≠ hU.baseCenter k) ∧
        q (hU.baseCenter k) = f (hT.baseCenter (j.succAbove l)) ∧ -x.2 (j.succAbove l) ≤ -y k ∧
        (f (hT.baseCenter (j.succAbove l)) = f (hT.baseCenter j) → k = 0) ∧
        (f (hT.baseCenter (j.succAbove l)) ≠ f (hT.baseCenter j) →
          k = l.natAdd 1 ∧ y k = x.2 (j.succAbove l)) := by
  intro x f l hne hfirst
  have hzero : (0 : Fin (1 + n)) = Fin.castAdd n (0 : Fin 1) := rfl
  have hhead : q (hU.baseCenter 0) = f (hT.baseCenter j) := by
    simpa only [hzero, Fin.addCases_left, f] using hRuling 0
  have htail : q (hU.baseCenter (l.natAdd 1)) = f (hT.baseCenter (j.succAbove l)) := by
    simpa only [Fin.addCases_right, Function.comp_apply, f] using hRuling (l.natAdd 1)
  by_cases h : f (hT.baseCenter (j.succAbove l)) = f (hT.baseCenter j)
  · have hjF : hT.baseCenter j ∈ (Φ.rayIdealSheaf k₀ (r 1)).support := by
      rw [hj, Φ.distinguishedPoint_mem_support_rayDivisor_iff k₀ σ (r 1)
          (IsLocalRing.closedPoint k₀), (r 1).toCone_le_iff σ, hσ, congrFun hr 1]
      exact subset_hull ⟨1, rfl⟩
    have hFiber := Φ.mem_support_rayBoundaryIdeal_hirzebruch_coordinateFiber_iff k₀ b e hΦ r hr 0
    have hlF : hT.baseCenter (j.succAbove l) ∈ (Φ.rayIdealSheaf k₀ (r 1)).support :=
      (hFiber _).mpr (h.trans ((hFiber _).mp hjF))
    have hbound : -x.2 (j.succAbove l) + -x.2 j ≤ (C).repr x.1 1 :=
      hT.add_base_orders_le_hirzebruch_fiber_degree k₀ b e hΦ hc r hr g hg 0 hlF hjF hne
    refine ⟨0, fun a ha ↦ (Fin.not_lt_zero a ha).elim, hhead.trans h.symm, ?_,
      fun _ ↦ rfl, fun hn ↦ (hn h).elim⟩
    simp only [hOrders, hzero, Fin.append_left]
    dsimp only [x] at hbound ⊢
    omega
  · have hl : hU.baseCenter (l.natAdd 1) ≠ hU.baseCenter 0 := fun he ↦
      h (htail.symm.trans ((congrArg q he).trans hhead))
    have hy : y (l.natAdd 1) = x.2 (j.succAbove l) := by
      simp only [hOrders, Fin.append_right, Function.comp_apply, x]
    exact ⟨l.natAdd 1, hFirst l hne hl hfirst, htail, by rw [hy], fun he ↦ (h he).elim,
      fun _ ↦ ⟨rfl, hy⟩⟩

include hg hbir in
/-- The first blowup over a specified Hirzebruch corner gives a two-link Sarkisov
path on the original resolution. Every vertex carries the same pole ideal and the
target tower resolves the same plane map. Centers from the contracted fiber's open
orbit lie over the first reverse center. Those from the other invariant fiber's
open orbit stay in its open orbit and preserve first occurrences.
A first center distinct from the pivot has a first center of at least its order
over the same ruling value, using the reverse corner over the contracted fiber.

The signed Hirzebruch parameter increases by one. The fiber degree is unchanged,
the transported base orders keep their relative order, and the strict section
through the pivot retains its coefficients at all surviving centers. The reverse
center has zero coefficient for this section. The Sarkisov bidegree
decreases when the selected order is greater than half the fiber degree. -/
theorem exists_sarkisov_path_of_toric_corner [X[k₀,Φ].IsProjectiveOver k₀]
    (σ : Φ.cones) (hσ : σ.val = hull ℝ (Set.range (i ∘ b))) (j : Fin (n + 1))
    (hj : hT.baseCenter j = (Φ.distinguishedSection (R := k₀) σ) (IsLocalRing.closedPoint k₀))
    (hfirst : ∀ l < j, hT.baseCenter l ≠ hT.baseCenter j) (D : Y.IdealSheafData) :
    let : Nonempty Φ.cones := hc.nonempty_cones
    let : SmoothOfRelativeDimension 2 f[Φ] :=
      rankTwo(b) ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k₀
    let : IsNoetherian X[k₀,Φ] := isNoetherian_of_finiteType f[Φ]
    let : Y.Over S := ⟨T.toBase ≫ f[Φ]⟩
    let : T.toBase.IsOver S := ⟨rfl⟩
    let : SmoothOfRelativeDimension 2 (Y ↘ S) := hT.smoothOfRelativeDimension f[Φ]
    let : Smooth (Y ↘ S) := SmoothOfRelativeDimension.smooth 2 _
    let : IsIntegral Y := hT.isIntegral f[Φ]
    let : IsModification T.toBase := hT.isModification_of_smoothOfRelativeDimension_two f[Φ]
    let x := coordinates(T,hT,g,f[Φ])
    let β := (C).repr x.1 1
    ∀ hpole : B[Φ].comap T.toBase = D * ramificationIdealSheaf k₀ T.toBase,
    let A : L[D] := ⟨Φ, hΦ, hc, T.toBase, inferInstance, inferInstance, hpole⟩
    ∃ (B : L[D]) (path : Fan.LogarithmicProjection.SarkisovPath A B)
      (d : Basis (Fin 2) ℤ N) (r' : Fin 4 ≃ B.fan.Ray)
      (hr' : (fun l ↦ (r' l).primitiveGenerator) = ![d 0, d 1, -d 0, (e + 1) • d 0 - d 1])
      (Z : Scheme) (U : BlowupTower X[k₀,B.fan] (1 + n) Z)
      (hU : IsClosedPointTower X[k₀,B.fan] U) (k : Y ≅ Z),
      @Quiver.Path.length _ Fan.LogarithmicProjection.sarkisovQuiver A B path = 2 ∧
      path.rationalMap = (Scheme.PartialIso.ofDenseOpenImmersions
        (Fan.zeroConeChartι k₀ A.fan) (Fan.zeroConeChartι k₀ B.fan)).toRationalMap ∧
      B.hom = k.hom ≫ U.toBase ∧ X[k₀,B.fan].IsProjectiveOver k₀ ∧
      (k.inv ≫ g) ≫ (P ↘ S) = U.toBase ≫ f[B.fan] ∧
      Scheme.BirationalOver (k.inv ≫ g) (𝟙 P) ∧
      let : SmoothOfRelativeDimension 2 f[B.fan] :=
        rankTwo(b) ▸ B.isRegular.smoothOfRelativeDimension_finiteFanSchemeToSpec k₀
      let : IsNoetherian X[k₀,B.fan] := by
        let : Smooth f[B.fan] := SmoothOfRelativeDimension.smooth 2 _
        exact isNoetherian_of_finiteType f[B.fan]
      B[B.fan].comap U.toBase =
        D.comap k.inv * hU.ramificationIdealSheafToBase k₀ ∧
      (∃ τ : B.fan.cones, τ.val = hull ℝ {i (d 1), i (-d 0)} ∧
        hU.baseCenter (Fin.castAdd n (0 : Fin 1)) = (B.fan.distinguishedSection (R := k₀) τ) pt) ∧
      (∀ (l : Fin n) (c : k₀ˣ), hT.baseCenter (j.succAbove l) = center[b,r 1,c] →
        hU.baseCenter (l.natAdd 1) = hU.baseCenter (Fin.castAdd n (0 : Fin 1))) ∧
      (∀ (l : Fin n) (c : k₀ˣ), hT.baseCenter (j.succAbove l) = center[b,r 3,c] →
        ∃ c' : k₀ˣ, hU.baseCenter (l.natAdd 1) = center[d,r' 3,c'] ∧
          ((∀ m < j.succAbove l, hT.baseCenter m ≠ hT.baseCenter (j.succAbove l)) →
            ∀ m < l.natAdd 1, hU.baseCenter m ≠ hU.baseCenter (l.natAdd 1))) ∧
      hU.strictTransformCoefficients (B.fan.rayIdealSheaf k₀ (r' 0)) =
        Fin.append (0 : Fin 1 → ℤ)
          (hT.strictTransformCoefficients (Φ.rayIdealSheaf k₀ (r 0)) ∘ j.succAbove) ∧
      let y := coordinates(U,hU,k.inv ≫ g,f[B.fan])
      let C' := B.fan.hirzebruchPicardBasis k₀ d (e + 1) B.isRegular r' hr'
      let β' := C'.repr y.1 1
      C'.repr y.1 0 = (C).repr x.1 0 + β + x.2 j ∧ β' = β ∧
      y.2 = Fin.append (fun _ : Fin 1 ↦ -β - x.2 j) (x.2 ∘ j.succAbove) ∧
      (∑ l, -y.2 l) = (∑ l, -x.2 l) + β + 2 * x.2 j ∧
      (β < 2 * (-x.2 j) →
        hirzebruchSarkisovBidegree β'.toNat (∑ l, -y.2 l).toNat <
          hirzebruchSarkisovBidegree β.toNat (∑ l, -x.2 l).toNat) ∧
      let f := ruling[b,e,r,hr]
      let q := ruling[d,e + 1,r',hr']
      ∀ l : Fin n, hT.baseCenter (j.succAbove l) ≠ hT.baseCenter j →
        (∀ a < j.succAbove l, hT.baseCenter a ≠ hT.baseCenter (j.succAbove l)) →
        ∃ a : Fin (1 + n), (∀ k < a, hU.baseCenter k ≠ hU.baseCenter a) ∧
          q (hU.baseCenter a) = f (hT.baseCenter (j.succAbove l)) ∧ -x.2 (j.succAbove l) ≤ -y.2 a ∧
          (f (hT.baseCenter (j.succAbove l)) = f (hT.baseCenter j) → a = 0) ∧
          (f (hT.baseCenter (j.succAbove l)) ≠ f (hT.baseCenter j) →
            a = l.natAdd 1 ∧ y.2 a = x.2 (j.succAbove l)) := by
  intro hcones hdim hNoeth hOver hToBase hdimY hSmoothY hInt hMod x β hpole A
  let := hcones
  let := hdim
  let := hNoeth
  let := hOver
  let := hToBase
  let := hdimY
  let := hSmoothY
  let := hInt
  let := hMod
  have hrays : Set.range (Fan.Ray.primitiveGenerator (Phi := Φ)) =
      {b 0, b 1, -b 0, e • b 0 - b 1} := by
    rw [← r.surjective.range_comp, Function.comp_def, hr]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  obtain ⟨Ψ, F, hΨ, hF, hcΨ, hcF, d, τ, s, t, v, w, q, r₀, r', hr₀, hr', Z, U, hU, k,
    hd₀, hd₁, hτ, hv, hw, hs, ht, hq, hq', -, hhead, hcoll, hstay, hruling, hfirst', hg', hbir',
    hmodq, -, -, -, hp, hcoord⟩ :=
    exists_sarkisov_decrease_of_toric_corner b e hΦ hc hrays σ hσ hT j hj
      (by simpa only [← hj] using hfirst) g (P ↘ S) hg hbir
  have hr₀' : r₀ = r := Equiv.ext fun l ↦ Fan.Ray.primitiveGenerator_injective
    (congrFun (hr₀.trans hr.symm) l)
  subst r₀
  let : Nonempty F.cones := hcF.nonempty_cones
  let : Nonempty Ψ.cones := hcΨ.nonempty_cones
  let : SmoothOfRelativeDimension 2 f[Ψ] :=
    rankTwo(b) ▸ hΨ.smoothOfRelativeDimension_finiteFanSchemeToSpec k₀
  let : IsNoetherian X[k₀,Ψ] := by
    let : Smooth f[Ψ] := SmoothOfRelativeDimension.smooth 2 _
    exact isNoetherian_of_finiteType f[Ψ]
  let : IsModification q := hmodq
  obtain ⟨hqOver, hkOver, hPole⟩ := hp
  obtain ⟨hpF, hpΨ, hpU⟩ := hPole D
    ((congrArg (fun I ↦ D * I) (hT.ramificationIdealSheafToBase_def k₀)).symm ▸ hpole)
  let M : L[D] := ⟨F, hF, hcF, q, hqOver, inferInstance, hpF⟩
  have hDominant : IsDominant (k.hom ≫ U.toBase) := by
    rw [← hq']
    infer_instance
  let B : L[D] := ⟨Ψ, hΨ, hcΨ, k.hom ≫ U.toBase, hkOver, hDominant, hpΨ⟩
  let p₀ : @Quiver.Path _ Fan.LogarithmicProjection.instQuiver A M :=
    Quiver.Path.nil.cons (Fan.LogarithmicProjection.StarStep.blowup hs hq)
  let p : @Quiver.Path _ Fan.LogarithmicProjection.instQuiver A B :=
    p₀.cons (Fan.LogarithmicProjection.StarStep.blowdown ht hq')
  let path := Fan.LogarithmicProjection.SarkisovPath.ofStar p
  refine ⟨B, path, d, r', hr', Z, U, hU, k, ?_, ?_, rfl,
    t.isProjectiveOver_of_common_pointBlowup k₀ s σ τ v w hv hw,
    hg', hbir', hpU, ⟨τ, hτ, hhead⟩, hcoll, hstay, ?_, ?_⟩
  · exact (Fan.LogarithmicProjection.SarkisovPath.length_ofStar p).trans rfl
  · exact (Fan.LogarithmicProjection.SarkisovPath.rationalMap_ofStar p).trans
      (Fan.LogarithmicProjection.pathRationalMap_eq_denseTorusPartialIso p)
  · have hσ₀ : (r 0).toCone ≤ σ := ((r 0).toCone_le_iff σ).mpr (by
      rw [congrFun hr 0, hσ]
      exact subset_hull (Set.mem_range_self (0 : Fin 2)))
    exact hT.strictTransformCoefficients_toric_corner k₀ hU b d e hΦ hΨ r r' hr hr' s t q k hq hq'
      hd₀ σ hσ₀ j hj hfirst
      (fun x ↦ by simpa only [zero_smul, zero_add, one_smul] using (hcoord 0 1 x).1)
  · obtain ⟨hclass, hsum, hlt⟩ := hcoord ((C).repr x.1 0) β x.2
    obtain ⟨ha, hβ, horders, hsum', hlt'⟩ := corner_bidegree_comparison k₀ b e hΦ hc r hr hT g hg hU
      (Ψ.hirzebruchPicardBasis k₀ d (e + 1) hΨ r' hr') k j hclass hsum hlt
    refine ⟨ha, hβ, horders, hsum', hlt', retained_orders_of_toric_corner_pivot k₀ b e hΦ hc r hr
      hT g hg hU σ hσ j hj _ _ horders ?_ hfirst'⟩
    have hcoord : d.coord 1 = b.coord 1 := d.ext fun l ↦ by
      simp only [Basis.coord_apply, Basis.repr_self]
      fin_cases l <;> simp [hd₀, hd₁]
    have heq := congrArg LinearMap.toAddMonoidHom hcoord
    simpa only [heq] using hruling (Fan.nonneg_or_nonpos_hirzebruch_ruling_character b e r hr)
      (heq ▸ Fan.nonneg_or_nonpos_hirzebruch_ruling_character d (e + 1) r' hr')

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
