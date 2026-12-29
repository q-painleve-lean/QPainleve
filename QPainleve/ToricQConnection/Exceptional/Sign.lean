/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Order
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import QPainleve.ToricQConnection.Exceptional.Chain
import QPainleve.LinearAlgebra.Exact.Finiteness

/-!
# Sign of the exceptional part for vanishing endpoints

For each boundary component take a chain with repeated occurrences of each
label in reverse blowup order. Its edge index is the negative of the cofiber Euler
characteristic. The sum of the resulting marked exceptional classes is
anti-effective when the endpoints vanish. The independence of the total
exceptional classes rules out cancellation between different components.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.BlowupTower

namespace QPainleve.ToricQConnection

universe u

section

variable {K ρ : Type*} [Ring K] {n : ρ → ℕ}
    {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (edge : ∀ r (j : Fin (n r)), V r j.succ →ₗ[K] V r j.castSucc)
    {X Y : Scheme.{u}} {m : ℕ} (T : BlowupTower X m Y)
    (σ : (Σ r, Fin (n r)) → Fin m)

/-- The contribution of the marked ray edges to the Picard group of the
blowup. Each edge contributes its forward index times the corresponding
total exceptional class. The index is the negative Euler characteristic
of the edge cofiber. We sum over the edges, so a finite marking suffices
even if infinitely many rays have no edges. As usual for a finitely supported
sum, the value is zero if infinitely many summands are nonzero. -/
noncomputable def markedExceptionalContribution : Additive (LineBundleClass Y) :=
  ∑ᶠ p : Σ r, Fin (n r), (edge p.1 p.2).index • Additive.ofMul (T.exceptionalClass (σ p))

theorem markedExceptionalContribution_eq_finsum :
    markedExceptionalContribution (V := V) edge T σ =
      ∑ᶠ p : Σ r, Fin (n r), (edge p.1 p.2).index • Additive.ofMul (T.exceptionalClass (σ p)) :=
  (rfl)

theorem markedExceptionalContribution_eq_sum [Fintype ρ] :
    markedExceptionalContribution (V := V) edge T σ =
      ∑ r, ∑ j, (edge r j).index • Additive.ofMul (T.exceptionalClass (σ ⟨r, j⟩)) := by
  rw [markedExceptionalContribution_eq_finsum, finsum_eq_sum_of_fintype, Fintype.sum_sigma]

/-- With every blowup marked once, the negative coefficients at the marked
centres give the exceptional contribution of the edge maps. -/
theorem picardHom_eq_markedExceptionalContribution
    (σ : (Σ r, Fin (n r)) ≃ Fin m) (d : Fin m → ℤ)
    (hd : ∀ r j, d (σ ⟨r, j⟩) = -(edge r j).index) :
    T.picardHom (0, -d) = markedExceptionalContribution (V := V) edge T σ.toEmbedding := by
  let := Fintype.ofEquiv (Fin m) σ.symm
  apply Additive.toMul.injective
  simp only [BlowupTower.picardHom_apply_toMul, toMul_zero, LineBundleClass.pullback_one,
    one_mul, markedExceptionalContribution_eq_finsum, finsum_eq_sum_of_fintype,
    toMul_sum, toMul_zsmul,
    toMul_ofMul]
  rw [← Equiv.prod_comp σ]
  simp only [Pi.neg_apply, hd, neg_neg, Equiv.toEmbedding_apply]

@[simp] theorem markedExceptionalContribution_eq_zero [∀ r j, Subsingleton (V r j)] :
    markedExceptionalContribution (V := V) edge T σ = 0 := by
  have h (r) (j) : (edge r j).index = 0 := by
    nontriviality K
    simp [LinearMap.index_eq_finrank_sub, Module.finrank_zero_of_subsingleton]
  simp [markedExceptionalContribution_eq_finsum, h]

end

namespace BoundaryChain

variable {K ρ : Type*} [Field K] {n : ρ → ℕ}
    {t : ∀ r, Fin (n r) → K} {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (A : ∀ r, BoundaryChain (t r) (V r))
    [∀ r, Subsingleton (V r 0)]
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).forward j)))

variable {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {m : ℕ}
    (J : Fin m → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (σ : (Σ r, Fin (n r)) ↪ Fin m)

include hk in
/-- On an ordered boundary blowup of a smooth surface, the exceptional
contribution is the negative of an effective class and is zero precisely for
the zero diagram. A repeated label specifies the same center on the original
boundary. The tower itself accounts for its successive infinitely near lifts.
The marking may include extra blowups outside the given chains. -/
theorem exceptional_sign_alongBoundary [∀ r, Subsingleton (V r (Fin.last (n r)))]
    [IsIntegral X] [IsNoetherian X] {k : Type u} [Field k]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    (hJ : ∀ j, ∃ p : B, IsClosed ({p} : Set B) ∧ (J j).val = (B.fromSpecResidueField p).ker)
    (hord : ∀ r a b, ConsecutiveCenters (t r) a b → σ ⟨r, b⟩ < σ ⟨r, a⟩)
    (hlabel : ∀ r a b, t r a = t r b → J (σ ⟨r, a⟩) = J (σ ⟨r, b⟩)) :
    let M := alongBoundary i J
    letI : IsIntegral M.1 := (isClosedPointTower_alongBoundary i J hJ).isIntegral f
    let c := markedExceptionalContribution (V := V) (fun r ↦ (A r).forward) M.2.toTower σ
    (-c) ∈ M.1.effectiveClasses ∧ (c = 0 ↔ ∀ r j, Subsingleton (V r j)) := by
  classical
  let := Fintype.ofInjective σ σ.injective
  let M := alongBoundary i J
  have ht := isClosedPointTower_alongBoundary i J hJ
  have : IsIntegral M.1 := ht.isIntegral f
  let E (p : Σ r, Fin (n r)) := Additive.ofMul (M.2.toTower.exceptionalClass (σ p))
  constructor
  case right =>
    rw [markedExceptionalContribution_eq_finsum, finsum_eq_sum_of_fintype]
    exact sum_index_smul_eq_zero_iff A hk E
      ((linearIndependent_exceptionalClass (ht.bijective_picardHom f).injective).comp σ σ.injective)
  let rays := Finset.univ.image (Sigma.fst : (Σ r, Fin (n r)) → ρ)
  have he : (Finset.univ : Finset (Σ r, Fin (n r))) =
      rays.sigma (fun r ↦ (Finset.univ : Finset (Fin (n r)))) := by
    ext p
    exact iff_of_true (Finset.mem_univ _)
      (Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p), Finset.mem_univ _⟩)
  rw [markedExceptionalContribution_eq_finsum, finsum_eq_sum_of_fintype, he, Finset.sum_sigma,
    ← Finset.sum_neg_distrib]
  apply M.1.effectiveClasses.sum_mem
  intro r _
  have : ∀ j, Module.Finite K (V r j) := LinearMap.finite_of_forall_finite_ker (A r).forward (hk r)
  apply (A r).neg_sum_index_smul_mem (fun j ↦ E ⟨r, j⟩)
  intro a b hab
  obtain ⟨-, heq, -⟩ := (consecutiveCenters_iff (t r)).mp hab
  exact sub_exceptionalClass_mem_effectiveClasses_alongBoundary i J (hord r a b hab)
    (congrArg Subtype.val (hlabel r a b heq).symm).le

end BoundaryChain

end QPainleve.ToricQConnection
