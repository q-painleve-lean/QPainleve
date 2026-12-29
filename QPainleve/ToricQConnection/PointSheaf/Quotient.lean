/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Weight
public import QPainleve.ToricQConnection.Exceptional.ZeroDegree
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Surjection
public import QPainleve.ToricQConnection.Ray.Additivity
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Class

/-! # Small effective quotients of stable families -/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open QPainleve TauCeti.AlgebraicGeometry.BlowupTower TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow

open QPainleve.ToricQConnection QPainleve.ToricQConnection.LocalizedRay

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}
  {n : ℕ} (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Module.Basis (Fin 2) ℤ N) (s : Fin n → Φ.Ray)
  (c : Fin n → kˣ)

local notation "d₂" => Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2)
local notation "model" => internalBlowupTower k b s c
local notation "U" => WithBoundary.toTower (Sigma.snd model)
local notation "hU" => isClosedPointTower_internalBlowupTower k b s c
local notation "D" ρ:arg =>
  @strictRayBoundaryClass k _ _ N V _ _ _ i Φ hc.nonempty_cones n hΦ d₂ _ U hU ρ
local notation "E" j:arg => Additive.ofMul (BlowupTower.exceptionalClass U j)
local notation "H" a:arg => Φ.rayChartDivisorToPicard k (h₀ := hc.nonempty_cones) hΦ a
local notation "π" => BlowupTower.toBase U

local notation "Y" => Sigma.fst (internalBlowupTower k b s c)
local notation "P" x:arg => Additive.ofMul (LineBundleClass.pullback π (Additive.toMul x))
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)

variable {K R W : Type*} [Field K] [CommSemiring R] [Algebra K R] [AddCommGroup W]
  [Module K W] (A : Φ.Ray → LocalizedRay K R W)
  (σ : (Σ r, Fin (A r).length) ≃ Fin n) (hs : ∀ r j, s (σ ⟨r, j⟩) = r)

local notation "χ" =>
  LinearMap.index (LinearMap.gluingDifference (fun r ↦ LocalizedRay.toTorus (A r)))
local notation "nₑ" r:arg j:arg => -LinearMap.index (LocalizedRay.edge (A r) j)

variable [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)))]
    (hf : ∀ r, (A r).FiniteEdges)
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).edge j)))

variable [IsAlgClosed k]

variable {t : ∀ r, Fin (A r).length → K}
  (D₀ : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
  (hedge : ∀ r, (D₀ r).forward = (A r).edge)
  (hord : ∀ r l j, ConsecutiveCenters (t r) l j → σ ⟨r, j⟩ < σ ⟨r, l⟩)
  (hlabel : ∀ r l j, t r l = t r j → c (σ ⟨r, l⟩) = c (σ ⟨r, j⟩))

include hedge hord hlabel

variable (C δ : Additive (LineBundleClass (internalBlowupTower k b s c).1)) (a : Φ.Ray → ℤ)

local notation "r₀" => ⟪P(H a), δ⟫
local notation "deg" => ∑ ρ, a ρ * LocalizedRay.multiplicity (A ρ)

variable {Λ X : Type*} [AddCommGroup X] [Module K X]
    {L : Λ → Module.End K X} {Q : Φ.Ray → Submodule K X} {g : X →ₗ[K] W}

variable [Module.Finite K ((∀ i, X ⧸ Q i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (Q i).mkQ))]
    (hst : Submodule.IsIndexStable L Q)
    (hpos : 0 < (LinearMap.pi fun i ↦ (Q i).mkQ).index)
    (hg : Function.Surjective g) (hinv : ∀ l, LinearMap.ker g ∈ (L l).invtSubmodule)
    (hmap : ∀ r, (Q r).map g ≤ LinearMap.range (A r).toTorus)

include hc hs hk hst hpos hg hinv hmap

/-- For a stable family of positive index, no nonzero quotient of smaller
than reference degree can have effective class. The local maps to the
quotient torus need not be injective. -/
theorem eq_zero_of_isIndexStable_of_sum_mul_multiplicity_lt [Fintype Φ.Ray]
    (hy : ∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0)
    (he : ∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = nₑ r j)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (heff : have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
            C ∈ (Y).effectiveClasses)
    (href : 0 ≤ r₀) (hlt : (deg) < r₀) :
    χ = 0 ∧ C = 0 ∧ Subsingleton W ∧ ∀ r j, Subsingleton ((A r).vertex j) := by
  have hχ := index_nonpos_of_sum_mul_multiplicity_lt
    k hΦ hc b s c A σ hs C δ a hy he hnef heff href hlt
  have hw : Subsingleton W := by
    by_contra! h
    have ht : LinearMap.ker g ≠ ⊤ :=
      mt LinearMap.ker_eq_top.mp (LinearMap.ne_zero_of_surjective hg)
    have hle := hst.index_le_index_gluingDifference_of_surjective hg ht hinv
      (p := fun r ↦ (A r).toTorus) hmap
    exact (hpos.trans_le hle).not_ge hχ
  exact eq_zero_of_finite_of_effective k hΦ hc b s c A σ hs hk D₀ hedge hord hlabel
    C δ hy he heff hχ

open _root_.CategoryTheory.Limits _root_.AlgebraicGeometry.Scheme.Modules
open _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

variable (M : (internalBlowupTower k b s c).1.Modules) [M.IsQuasicoherent] [M.IsFiniteType]

local notation "geom" => isProjectiveOver_and_isIntegral_internalBlowupTower k hΦ hc b s c

/-- An ordinary quotient sheaf whose weighted degree is strictly below
the reference degree vanishes, including when its support is contracted
by the nef class. -/
theorem isZero_of_isIndexStable_of_sum_mul_multiplicity_lt [Fintype Φ.Ray]
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (href : 0 ≤ r₀) (hlt : (deg) < r₀) :
    let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
    have := (geom).2.1
    have := (geom).2.2.1
    have := (geom).2.2.2.1
    ∀ hM : genericPoint ↥(Y) ∉ M.stalkSupport,
      lengthEulerChar k M ≤ χ →
      (∀ ρ, ⟪D ρ, M.torsionClass hM + χ • δ⟫ = 0) →
      (∀ r j, ⟪E(σ ⟨r, j⟩), M.torsionClass hM + χ • δ⟫ = nₑ r j) →
      IsZero M := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, hn, hu, hd⟩ := geom
  dsimp only
  intro hM hχ hy he
  obtain ⟨hi, hz, _⟩ := eq_zero_of_isIndexStable_of_sum_mul_multiplicity_lt
    k hΦ hc b s c A σ hs hk D₀ hedge hord hlabel (M.torsionClass hM) δ a hst hpos hg hinv hmap
    hy he hnef (M.torsionClass_mem_effectiveClasses hM) href hlt
  exact M.isZero_of_finite_stalkSupport_of_lengthEulerChar_nonpos k
    ((M.torsionClass_eq_zero_iff_finite_stalkSupport hM k hd).mp hz) (hχ.trans hi.le)

variable {F : (internalBlowupTower k b s c).1.Modules} [F.IsQuasicoherent] [F.IsFiniteType]

omit hk
include hf

/-- For a pair of coherent torsion sheaves representing the lower and upper
cohomology, stability forces concentration in degree zero and a graph line
when a nonzero lower term would have nonzero torus. The lower term needs
no matching of classes or Euler characteristics with its own rays. -/
theorem isZero_and_graphLineProperty_of_isIndexStable
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (ha : ∀ r, 0 < a r)
    {S T Z : Type*} [CommSemiring S] [Algebra K S] [CommSemiring T] [Algebra K T]
    [AddCommGroup Z] [Module K Z]
    {J : Φ.Ray → LocalizedRay K S Z} {G : Φ.Ray → LocalizedRay K T X}
    [Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (J r).toTorus)))]
    (e : ∀ r, BaseShortExact (J r) (G r) (A r))
    (hj : ∀ r, (J r).FiniteEdges) (hG : ∀ r, (G r).FiniteEdges)
    (ht : Module.Finite K Z → Subsingleton Z) (hl : ¬IsZero F → Nontrivial Z)
    (τ : (Σ r, Fin (G r).length) ≃ Fin n) (hτ : ∀ r j, s (τ ⟨r, j⟩) = r)
    (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (hdeg : ∀ r j, ⟪E(τ ⟨r, j⟩), δ⟫ = -((G r).edge j).index) :
    let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
    have := (geom).2.1
    have := (geom).2.2.1
    have := (geom).2.2.2.1
    ∀ (hM : genericPoint ↥(Y) ∉ M.stalkSupport) (hF : genericPoint ↥(Y) ∉ F.stalkSupport),
      (∀ ρ, ⟪D ρ, M.torsionClass hM - F.torsionClass hF⟫ = 0) →
      (∀ r j, ⟪E(τ ⟨r, j⟩), M.torsionClass hM - F.torsionClass hF + δ⟫ =
        -((G r).edge j).index) →
      lengthEulerChar k M - lengthEulerChar k F = 1 →
      lengthEulerChar k M ≤ χ →
      (∀ ρ, ⟪D ρ, M.torsionClass hM + χ • δ⟫ = 0) →
      (∀ r j, ⟪E(σ ⟨r, j⟩), M.torsionClass hM + χ • δ⟫ = nₑ r j) →
      IsZero F ∧ (π ≫ fZ).graphLineProperty (Core.mk M) := by
  let : (Y).Over (Spec (.of k)) := ⟨π ≫ fZ⟩
  obtain ⟨hp, hi, hn, hu, hd⟩ := geom
  dsimp only
  let := Fintype.ofFinite Φ.Ray
  intro hM hF htotal hmark hdiff hχ hy he
  have := hc.nonempty_cones
  have hcl : M.torsionClass hM = F.torsionClass hF := by
    apply sub_eq_zero.mp
    refine eq_zero_of_exceptionalDegrees_add_zsmul_eq k hΦ hc b s c _ δ htotal 1 fun i ↦ ?_
    obtain ⟨⟨r, j⟩, rfl⟩ := τ.surjective i
    rw [one_smul, one_mul, hmark, hdeg]
  have hz : IsZero F := by
    by_contra hf'
    have hlt : (deg) < r₀ := by
      rw [← sum_mul_multiplicity_eq_classIntersectionNumber_pullback
          k hΦ hc b s c G τ hτ δ a hδ hdeg,
        sum_mul_multiplicity_eq_add_of_exact e hj hG hf, lt_add_iff_pos_left]
      exact (sum_mul_multiplicity_pos_iff_nontrivial J hj a ha ht).mpr (hl hf')
    have href := lt_of_le_of_lt
      (dotProduct_nonneg_of_nonneg (v := a) (w := fun r ↦ (A r).multiplicity)
        (fun r ↦ (ha r).le) (fun r ↦ (multiplicity_nonneg_and_eq_zero_iff A r (hf r)).1)) hlt
    have hm := isZero_of_isIndexStable_of_sum_mul_multiplicity_lt k hΦ hc b s c A σ hs
      (fun r j ↦ ((A r).finiteEdges_iff.mp (hf r) j).1) D₀ hedge hord hlabel δ a
      hst hpos hg hinv hmap M hnef href.le hlt hM hχ hy he
    exact M.not_isZero_of_torsionClass_eq_of_lengthEulerChar_lt hM k hd hF hcl
      (sub_pos.mp (hdiff.symm ▸ zero_lt_one)) hm
  rw [F.torsionClass_eq_zero_of_isZero hF hz] at hcl
  rw [lengthEulerChar_eq_zero_of_isZero k hz, sub_zero] at hdiff
  exact ⟨hz, (M.graphLineProperty_iff_torsionClass_eq_zero_and_lengthEulerChar_eq_one
    hM k hd).mpr ⟨hcl, hdiff⟩⟩

end TauCeti.Toric.Fan
