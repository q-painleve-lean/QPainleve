/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.ExceptionalOrder
public import QPainleve.ToricQConnection.Exceptional.Chain

/-!
# Sign of the exceptional part for vanishing endpoints

For each boundary component take a chain with arrows ordered oppositely
to the blowups. Its edge index is the negative of the cofiber Euler
characteristic. The sum of the resulting marked exceptional classes is
anti-effective when the endpoints vanish. The independence of the total
exceptional classes rules out cancellation between different components.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.BlowupTower

namespace QPainleve.ToricQConnection.BoundaryChain

universe u

variable {K ρ : Type*} [Field K] [Fintype ρ] {n : ρ → ℕ}
    {t : ∀ r, Fin (n r) → K} {V : ∀ r, Fin (n r + 1) → Type*}
    [∀ r j, AddCommGroup (V r j)] [∀ r j, Module K (V r j)]
    (A : ∀ r, BoundaryChain (t r) (V r))
    [∀ r, Subsingleton (V r 0)]
    (hk : ∀ r j, Module.Finite K (LinearMap.ker ((A r).forward j)))

include hk in
/-- In independent exceptional coordinates the total point part vanishes
exactly when every vertex vanishes. Only the base vertices need to be zero
for this detection result. -/
theorem sum_index_smul_eq_zero_iff {G : Type*} [AddCommGroup G]
    (E : (Σ r, Fin (n r)) → G) (hE : LinearIndependent ℤ E) :
    (∑ r, ∑ j, ((A r).forward j).index • E ⟨r, j⟩) = 0 ↔
      ∀ r j, Subsingleton (V r j) := by
  constructor
  · intro h r
    have hc := (Fintype.linearIndependent_iff.mp hE)
      (fun p ↦ ((A p.1).forward p.2).index) (by rwa [Fintype.sum_sigma])
    exact ((A r).forall_index_eq_zero_iff (hk r)).mp fun j ↦ hc ⟨r, j⟩
  · intro h
    exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [((A r).forall_index_eq_zero_iff (hk r)).mpr (h r) j, zero_smul]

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
    (hord : ∀ r, StrictAnti (fun j ↦ σ ⟨r, j⟩))
    (hlabel : ∀ r a b, t r a = t r b → J (σ ⟨r, a⟩) = J (σ ⟨r, b⟩)) :
    let M := alongBoundary i J
    letI : IsIntegral M.1 := (isClosedPointTower_alongBoundary i J hJ).isIntegral f
    let c := ∑ r, ∑ j, ((A r).forward j).index •
      Additive.ofMul (M.2.toTower.exceptionalClass (σ ⟨r, j⟩))
    (-c) ∈ M.1.effectiveClasses ∧ (c = 0 ↔ ∀ r j, Subsingleton (V r j)) := by
  let M := alongBoundary i J
  have ht := isClosedPointTower_alongBoundary i J hJ
  have : IsIntegral M.1 := ht.isIntegral f
  let E (p : Σ r, Fin (n r)) := Additive.ofMul (M.2.toTower.exceptionalClass (σ p))
  refine ⟨?_, sum_index_smul_eq_zero_iff A hk E
    ((linearIndependent_exceptionalClass (ht.bijective_picardHom f).injective).comp σ σ.injective)⟩
  rw [← Finset.sum_neg_distrib]
  apply M.1.effectiveClasses.sum_mem
  intro r _
  have : ∀ j, Module.Finite K (V r j) := (A r).finite_vertex (hk r)
  apply (A r).neg_sum_index_smul_mem (fun j ↦ E ⟨r, j⟩)
  intro a b hab
  obtain ⟨hlt, heq, -⟩ := (consecutiveCenters_iff (t r)).mp hab
  exact sub_exceptionalClass_mem_effectiveClasses_alongBoundary i J (hord r hlt)
    (congrArg Subtype.val (hlabel r a b heq).symm).le

end QPainleve.ToricQConnection.BoundaryChain
