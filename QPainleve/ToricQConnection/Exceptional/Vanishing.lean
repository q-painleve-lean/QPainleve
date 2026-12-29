/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.RayIndex
public import QPainleve.ToricQConnection.Exceptional.Sign
import TauCeti.AlgebraicGeometry.Birational.KrullDimension
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Effective

/-!
# Vanishing of a degree-zero diagram

The Euler characteristic of the gluing map controls the torus module
and the base of every ray. The exceptional part controls the remaining
vertices. We use the total exceptional classes in reverse blowup order,
so the coefficient of a marked class is the index of the forward map,
the negative Euler characteristic of its cofiber.

For a projective surface the monoid of effective classes is pointed. This gives
the vanishing test for an ordinary quotient with effective exceptional
class and nonpositive Euler characteristic. The field of the surface
can be imperfect since each point blowup preserves regularity.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LinearMap
open TauCeti.AlgebraicGeometry.BlowupTower

namespace QPainleve.ToricQConnection.LocalizedRay

universe u

variable {K R W ι : Type*} [Field K] [CommSemiring R] [Algebra K R]
    [AddCommGroup W] [Module K W] [Fintype ι] (A : ι → LocalizedRay K R W)

section

variable {X Y : Scheme.{u}} {m : ℕ} (T : BlowupTower X m Y)
    (σ : (Σ r, Fin (A r).length) → Fin m)

/-- The contribution of the marked ray edges to the Picard group of the
blowup. Each edge contributes its forward index times the corresponding
total exceptional class. The index is the negative Euler characteristic
of the edge cofiber. -/
noncomputable def markedExceptionalContribution : Additive (LineBundleClass Y) :=
  ∑ r, ∑ j, ((A r).edge j).index • Additive.ofMul (T.exceptionalClass (σ ⟨r, j⟩))

theorem markedExceptionalContribution_eq_sum :
    markedExceptionalContribution A T σ =
      ∑ r, ∑ j, ((A r).edge j).index • Additive.ofMul (T.exceptionalClass (σ ⟨r, j⟩)) := by rfl

end

variable [Module.Finite K (ker (gluingDifference (fun r ↦ (A r).toTorus)))]
    (hf : ∀ r, (A r).FiniteEdges) (h : ι → ℤ) (hh : ∀ r, 0 < h r)
    (hk : ∀ r j, Module.Finite K (ker ((A r).edge j)))
    {t : ∀ r, Fin (A r).length → K}
    (D : ∀ r, BoundaryChain (t r) (fun j ↦ ↥((A r).vertex j)))
    (hedge : ∀ r, (D r).forward = (A r).edge)
    {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {m : ℕ}
    (J : Fin m → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (σ : (Σ r, Fin (A r).length) ↪ Fin m)
    [IsIntegral X] {k : Type u} [Field k]
    (hJ : ∀ j, ∃ p : B, IsClosed ({p} : Set B) ∧ (J j).val = (B.fromSpecResidueField p).ker)
    (hord : ∀ r, StrictAnti (fun j ↦ σ ⟨r, j⟩))
    (hlabel : ∀ r a b, t r a = t r b → J (σ ⟨r, a⟩) = J (σ ⟨r, b⟩))

include hedge hJ hord hlabel

include hk in
/-- For a finite-dimensional torus and nonpositive Euler characteristic the torus vanishes,
the exceptional contribution is anti-effective, and every nonzero diagram
has nonzero exceptional contribution. This direction needs no projectivity. -/
theorem exceptional_sign_of_index_nonpos [Module.Finite K W] [IsNoetherian X]
    (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f]
    (hχ : (gluingDifference (fun r ↦ (A r).toTorus)).index ≤ 0) :
    let M := alongBoundary i J
    letI : IsIntegral M.1 := (isClosedPointTower_alongBoundary i J hJ).isIntegral f
    let c := markedExceptionalContribution A M.2.toTower σ
    Subsingleton W ∧ -c ∈ M.1.effectiveClasses ∧
      (c = 0 ↔ ∀ r j, Subsingleton ((A r).vertex j)) := by
  obtain ⟨hw, hv⟩ := (index_gluingDifference_nonpos_iff_of_finite A).mp hχ
  have : ∀ r, Subsingleton ((A r).vertex (Fin.last (A r).length)) :=
    fun r ↦ (A r).close.surjective.subsingleton
  have hk' : ∀ r j, Module.Finite K (ker ((D r).forward j)) := by
    intro r j
    rw [hedge]
    exact hk r j
  refine ⟨hw, ?_⟩
  simpa only [hedge, markedExceptionalContribution_eq_sum] using
    BoundaryChain.exceptional_sign_alongBoundary D hk' i J σ f hJ hord hlabel

variable (k) [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

include hf hh in
/-- On a projective surface, the zero diagram is characterized by three
weak inequalities: nonpositive weighted degree, nonpositive Euler characteristic
and effectiveness of the exceptional contribution. -/
theorem degree_nonpos_and_index_nonpos_and_exceptional_mem_effectiveClasses_iff :
    let M := alongBoundary i J
    letI : IsIntegral M.1 :=
      (isClosedPointTower_alongBoundary i J hJ).isIntegral (X ↘ Spec (.of k))
    let c := markedExceptionalContribution A M.2.toTower σ
    (∑ r, h r * (A r).multiplicity) ≤ 0 ∧
      (gluingDifference (fun r ↦ (A r).toTorus)).index ≤ 0 ∧ c ∈ M.1.effectiveClasses ↔
      Subsingleton W ∧ ∀ r j, Subsingleton ((A r).vertex j) := by
  let f := X ↘ Spec (.of k)
  let M := alongBoundary i J
  let T := M.2.toTower
  have ht := isClosedPointTower_alongBoundary i J hJ
  have : IsIntegral M.1 := ht.isIntegral f
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hk : ∀ r j, Module.Finite K (ker ((A r).edge j)) :=
    fun r j ↦ ((A r).finiteEdges_iff.mp (hf r) j).1
  constructor
  · rintro ⟨hr', hχ, hc⟩
    have hr := hr'.antisymm (Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hh r).le (multiplicity_nonneg_and_eq_zero_iff A r (hf r)).1)
    have := (sum_mul_multiplicity_eq_zero_iff_finite A hf h hh).mp hr
    obtain ⟨hw, hn, hz⟩ :=
      exceptional_sign_of_index_nonpos A hk D hedge i J σ hJ hord hlabel f hχ
    refine ⟨hw, hz.mp ?_⟩
    let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
    have : M.1.IsProjectiveOver k := T.isProjectiveOver k (h := ⟨rfl⟩)
    have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
    have : IsRegular X := IsRegular.of_smooth f
    have : IsRegular M.1 := (ht.isRegularPointTower f).isRegular
    have : IsModification T.toBase := (ht.isRegularPointTower f).isModification_toBase
    have hdim : topologicalKrullDim M.1 = 2 := by
      rw [(IsModification.birational T.toBase).topologicalKrullDim_eq_of_locallyOfFiniteType
        (M.1 ↘ Spec (.of k)) f]
      exact topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 2)
    exact Chow.eq_zero_of_mem_effectiveClasses_of_neg_mem k hdim hc hn
  · rintro ⟨hw, hv⟩
    have hr := (sum_mul_multiplicity_eq_zero_iff_finite A hf h hh).mpr inferInstance
    have hχ := (index_gluingDifference_nonpos_iff_of_finite A).mpr ⟨hw, fun r ↦ hv r 0⟩
    have hs := exceptional_sign_of_index_nonpos A hk D hedge i J σ hJ hord hlabel f hχ
    exact ⟨hr.le, hχ, (hs.2.2.mpr hv).symm ▸ M.1.effectiveClasses.zero_mem⟩

end QPainleve.ToricQConnection.LocalizedRay
