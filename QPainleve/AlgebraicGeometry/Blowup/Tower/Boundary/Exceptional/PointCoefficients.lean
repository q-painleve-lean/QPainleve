/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.TreeDegree
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.PointCoefficients
public import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-! # Point coevaluation on the total exceptional chains of a boundary tower -/

public section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules LineBundleClass

universe u w

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [projective : X.IsProjectiveOver k]
    [smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [rational : Scheme.IsRationalOver (X ↘ Spec (.of k))]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]

include projective smooth rational in
/-- A single point coevaluation computes every exceptional coefficient. The
line coefficient has rank one. On each total exceptional chain with positive
weakly decreasing intersections, the coefficient has rank given by the first
intersection. Both lie in degree zero, even for points on the nodes. -/
theorem exists_coevaluation_singleDegreeProperty_alongBoundary
    [HasDerivedCategory.{u} (alongBoundary i J).1.Modules]
    (ht : IsClosedPointTower X (alongBoundary i J).2.toTower)
    (p : (alongBoundary i J).1) (hp : IsClosed {p}) (D : InvertibleSheaf (alongBoundary i J).1) :
    let M := alongBoundary i J
    let T := M.2.toTower
    letI : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    let F := singleFunctor M.1.Modules (0 : ℤ)
    let P := F.obj (Scheme.skyscraperResidueField p)
    let H : DerivedCategory M.1.Modules := F.obj D.obj
    let q : Fin n → ℤ := fun b ↦ Chow.classIntersectionNumber k M.1 (mk D)⁻¹ (T.exceptionalClass b)
    ∃ (A : DerivedCategory M.1.Modules) (π : A ⟶ P) (δ : P ⟶ H⟦(2 : ℤ)⟧)
        (ω : H⟦(2 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk π δ ω ∈ distTriang _ ∧ (singleton H).triangEnvelope.leftOrthogonal A ∧
      δ ≠ 0 ∧ singleDegreeProperty k 0 1 ((coevaluationCoefficients k H 2).obj P) ∧
      ∀ a : Fin n, let S := {b | a ≤ b ∧ (J b).val = (J a).val}
        AntitoneOn q S → (∀ b ∈ S, 0 < q b) →
        let I := (T.totalExceptional a).val
        ∀ L : InvertibleSheaf I.subscheme,
          mk L = LineBundleClass.pullback I.subschemeι (T.exceptionalTail a) →
          singleDegreeProperty k 0 (q a).toNat
            ((coevaluationCoefficients k
              (F.obj ((pushforward I.subschemeι).obj L.obj)) 1).obj A) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  let g := M.1 ↘ Spec (.of k)
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsIntegral X := rational.isIntegral_of_smooth
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hreg := ht.isRegularPointTower f
  have : IsIntegral M.1 := hreg.isIntegral
  have : M.1.IsProjectiveOver k := T.isProjectiveOver k
  have : Scheme.IsRationalOver g := hreg.isRationalOver f
  have : SmoothOfRelativeDimension 2 g := ht.smoothOfRelativeDimension f
  have : Smooth g := SmoothOfRelativeDimension.smooth 2 g
  have : IsLocallyNoetherian M.1 := LocallyOfFiniteType.isLocallyNoetherian g
  have h₀ :=
    M.1.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace k
  have hH (j : ℕ) : Subsingleton (Cohomology (𝟙_ M.1.Modules) (j + 1)) :=
    (subsingleton_cohomology_congr (InvertibleSheaf.trivialObjIsoUnit M.1) _).mp
      (M.1.subsingleton_cohomology_trivial_of_isRationalOver k (Nat.succ_pos j))
  intro _ _ F P H q
  have := isRegularLocalRing_stalk_of_smooth g p
  have hd := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq g 2).mp inferInstance).2 p hp
  have hr := g.residueDegree_eq_one_of_isClosed hp
  obtain ⟨A, π, δ, ω, hT, hA, hδ⟩ :=
    exists_coevaluation_skyscraperResidueField D h₀.surjective hH hd hr
  refine ⟨A, π, δ, ω, hT, hA, hδ, ?_, ?_⟩
  · obtain ⟨hf, he, hv⟩ :=
      finite_and_finrank_eq_one_and_subsingleton_hom_shift_of_invertible hd hr D
    rw [singleDegreeProperty_coevaluationCoefficients_iff, sub_zero]
    exact ⟨hv, hf, he⟩
  intro a S hm hp' I L hL
  obtain ⟨N, hN⟩ := mk_surjective ((mk D)⁻¹ * T.exceptionalTail a)
  have hdeg := hasNonnegativeTreeDegree_totalExceptional_alongBoundary i J k ht a
    (mk D)⁻¹ N hm hp' hN
  have ha := hp' a ⟨le_rfl, rfl⟩
  rw [show (q a).toNat = (q a - 1).toNat + 1 by omega]
  exact hdeg.singleDegreeProperty_coevaluationCoefficients D h₀.surjective hH L
    (by rw [hN, mul_inv_cancel_left, hL]) hd hr
    (fun _ ↦ (T.totalExceptional a).property.exists_stalkIdeal_eq_span_singleton p) hT hA
    ((singleton H).triangEnvelope.le_shift (2 : ℤ) H ((singleton H).le_triangEnvelope H (by simp)))

end TauCeti.AlgebraicGeometry.BlowupTower
