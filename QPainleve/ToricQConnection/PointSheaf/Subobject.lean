/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Exceptional.Weight
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
public import QPainleve.ToricQConnection.Ray.Additivity

/-! # Index stability from the degrees of invariant subspaces -/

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
local notation "pull" x:arg => Additive.ofMul (LineBundleClass.pullback π (Additive.toMul x))
local notation "fZ" => ((Φ.finiteFanScheme k) ↘ Spec (CommRingCat.of k))
local notation "B" => (@classIntersectionNumber k _ Y ⟨π ≫ fZ⟩)
local notation "⟪" x ", " y "⟫" => B (Additive.toMul x) (Additive.toMul y)

variable [PerfectField k] {K R X Λ : Type*} [Field K] [CommSemiring R]
    [Algebra K R] [AddCommGroup X] [Module K X]
    {L : Λ → Module.End K X} {P : Φ.Ray → Submodule K X}
    (δ : Additive (LineBundleClass (internalBlowupTower k b s c).1)) (a : Φ.Ray → ℤ)

local notation "r₀" => ⟪pull(H a), δ⟫

include hc in
/-- The diagonal index is nonpositive on a subspace realized by local restrictions
with finite-dimensional kernels, degree below the reference degree and effective class. -/
theorem diagonalIndex_nonpos_of_sum_mul_multiplicity_lt [Fintype Φ.Ray]
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (href : 0 ≤ r₀) (S : Submodule K X)
    (A : Φ.Ray → LocalizedRay K R S) (σ : (Σ r, Fin (A r).length) ≃ Fin n)
    (C : Additive (LineBundleClass Y))
    (hk : ∀ r, Module.Finite K (LinearMap.ker (A r).toTorus))
    (hr : ∀ r, LinearMap.range (A r).toTorus = (P r).comap S.subtype)
    (hs : ∀ r j, s (σ ⟨r, j⟩) = r)
    (heff : have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
            C ∈ (Y).effectiveClasses)
    (hlt : (∑ r, a r * (A r).multiplicity) < r₀) :
    let χ := (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)).index
    (∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0) →
    (∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = -((A r).edge j).index) →
    Submodule.diagonalIndex P S ≤ 0 := by
  intro χ hy he
  have hχ := index_nonpos_of_sum_mul_multiplicity_lt
    k hΦ hc b s c A σ hs C δ a hy he hnef heff href hlt
  rw [Submodule.diagonalIndex_def]
  let idx (Q : Φ.Ray → Submodule K S) := (LinearMap.pi fun r ↦ (Q r).mkQ).index
  refine (congrArg idx (funext hr)).symm.le.trans ?_
  let p := fun r ↦ (A r).toTorus
  by_cases hd : Module.Finite K (LinearMap.ker
      (LinearMap.pi fun r ↦ (LinearMap.range (p r)).mkQ))
  · have := (LinearMap.finite_ker_gluingDifference_iff p).mpr ⟨hd, inferInstance⟩
    rw [LinearMap.index_gluingDifference_eq_add_finrank_ker] at hχ
    exact (le_add_of_nonneg_right (Int.natCast_nonneg _)).trans hχ
  · -- An infinite-dimensional diagonal kernel has finrank zero.
    unfold idx
    rw [LinearMap.index_eq_finrank_sub, Module.finrank_of_not_finite hd]
    exact sub_nonpos.mpr (Int.natCast_nonneg _)

include hc in
/-- For a short exact realization of each invariant subspace, both the strict
degree bound and the finite defects on the subspace follow from the quotient.
Subobject restrictions may have finite-dimensional kernels. The quotient
restrictions need only contain the image steps. -/
theorem isIndexStable_of_baseShortExact
    {T U₀ : Type*} [CommSemiring T] [Algebra K T] [CommSemiring U₀] [Algebra K U₀]
    (G : Φ.Ray → LocalizedRay K T X) (hG : ∀ r, (G r).FiniteEdges)
    [Module.Finite K (LinearMap.ker (LinearMap.pi fun i ↦ (P i).mkQ))]
    [Module.Finite K ((∀ i, X ⧸ P i) ⧸ LinearMap.range (LinearMap.pi fun i ↦ (P i).mkQ))]
    (τ : (Σ r, Fin (G r).length) ≃ Fin n) (hτ : ∀ r j, s (τ ⟨r, j⟩) = r)
    (hδ : ∀ ρ, ⟪D ρ, δ⟫ = 0)
    (hdeg : ∀ r j, ⟪E(τ ⟨r, j⟩), δ⟫ = -((G r).edge j).index)
    (hnef : LineBundleClass.IsNef k (fZ) (Additive.toMul (H a)))
    (ha : ∀ r, 0 < a r)
    (hsub : ∀ S : Submodule K X, S ≠ ⊥ → S ≠ ⊤ → (∀ l, S ∈ (L l).invtSubmodule) →
      ∃ (A : Φ.Ray → LocalizedRay K R S) (σ : (Σ r, Fin (A r).length) ≃ Fin n)
        (C : Additive (LineBundleClass Y)) (J : Φ.Ray → LocalizedRay K U₀ (X ⧸ S)),
        let χ := (LinearMap.gluingDifference (fun r ↦ (A r).toTorus)).index
        (∀ r, Module.Finite K (LinearMap.ker (A r).toTorus)) ∧
        (∀ r, LinearMap.range (A r).toTorus = (P r).comap S.subtype) ∧
        (∀ r j, s (σ ⟨r, j⟩) = r) ∧
        (have := isIntegral_internalBlowupTower k b s c (h₀ := hc.nonempty_cones) hΦ
         C ∈ (Y).effectiveClasses) ∧
        (∀ ρ, ⟪D ρ, C + χ • δ⟫ = 0) ∧
        (∀ r j, ⟪E(σ ⟨r, j⟩), C + χ • δ⟫ = -((A r).edge j).index) ∧
        (∀ r, (A r).FiniteEdges) ∧ (∀ r, (J r).FiniteEdges) ∧
        Nonempty (∀ r, BaseShortExact (A r) (G r) (J r)) ∧
        Module.Finite K (LinearMap.ker (LinearMap.gluingDifference (fun r ↦ (J r).toTorus))) ∧
        (∀ r, (P r).map S.mkQ ≤ LinearMap.range (J r).toTorus) ∧
        (Module.Finite K (X ⧸ S) → Subsingleton (X ⧸ S))) :
    Submodule.IsIndexStable L P := by
  let := Fintype.ofFinite Φ.Ray
  rw [Submodule.isIndexStable_iff]
  intro S hb ht hi
  obtain ⟨A, σ, C, J, hA, hr, hs, heff, hy, he, hf, hj, ⟨e⟩, hk, hmap, hv⟩ := hsub S hb ht hi
  have := Submodule.finite_ker_pi_mkQ_of_le_range
    (S := fun i ↦ (P i).map S.mkQ) (p := fun i ↦ (J i).toTorus) hmap
  have hfin := Submodule.finiteDimensional_ker_pi_mkQ_comap P S.injective_subtype
  refine ⟨hfin,
    (Submodule.finite_cokernel_iff_finite_kernel_pi_mkQ P (LinearMap.exact_subtype_mkQ S)
      S.mkQ_surjective).mpr this, ?_⟩
  have hn : 0 ≤ ∑ r, a r * (A r).multiplicity :=
    dotProduct_nonneg_of_nonneg (v := a) (w := fun r ↦ (A r).multiplicity)
      (fun r ↦ (ha r).le)
      (fun r ↦ ((A r).multiplicity_nonneg_and_eq_zero_iff_of_finite_ker (hf r)).1)
  have hlt : (∑ r, a r * (A r).multiplicity) < r₀ := by
    rw [← sum_mul_multiplicity_eq_classIntersectionNumber_pullback
        k hΦ hc b s c G τ hτ δ a hδ hdeg,
      sum_mul_multiplicity_eq_add_of_exact e hf hG hj, lt_add_iff_pos_right]
    exact (sum_mul_multiplicity_pos_iff_nontrivial J hj a ha hv).mpr
      (not_subsingleton_iff_nontrivial.mp (mt Submodule.Quotient.subsingleton_iff.mp ht))
  exact diagonalIndex_nonpos_of_sum_mul_multiplicity_lt k hΦ hc b s c δ a hnef
    (hn.trans hlt.le) S A σ C hA hr hs heff hlt hy he

end TauCeti.Toric.Fan
