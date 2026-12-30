/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.SingleDegree
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Integral.Total
import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Rational

/-! # Testing factors for blowups along the boundary -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory DerivedCategory
open CategoryTheory.Pretriangulated CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u w

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]

include smooth in
/-- The exceptional tail restricted to a total transform tests the rank and
shift of the corresponding normal factor in an adapted filtration. -/
theorem singleDegreeProperty_iff_nonempty_iso_normal_alongBoundary
    [HasDerivedCategory.{u} (alongBoundary i J).1.Modules]
    (ht : IsClosedPointTower X (alongBoundary i J).2.toTower) (a : Fin n) :
    let M := alongBoundary i J
    let T := M.2.toTower
    letI : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    let F := singleFunctor M.1.Modules (0 : ℤ)
    let G := fun j ↦ F.obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional j).val.pushforwardSubscheme)
    let I := (T.totalExceptional a).val
    ∀ L : InvertibleSheaf I.subscheme,
      mk L = LineBundleClass.pullback I.subschemeι (T.exceptionalTail a) →
      ∀ {V : ComposableArrows (DerivedCategory M.1.Modules) n} (S : V.DistinguishedFactors),
      (∀ j, (singleton (G j)).triangEnvelope (S.obj j)) →
      (ofObj fun B : InvertibleSheaf X ↦
        F.obj ((InvertibleSheaf.pullback T.toBase).obj B).obj).triangEnvelope V.left →
      ∀ (d t : ℤ) (r : ℕ),
      singleDegreeProperty k t r
        ((coevaluationCoefficients k
          (F.obj ((pushforward I.subschemeι).obj L.obj)) d).obj V.right) ↔
        Nonempty (S.obj a ≅ ⨁ fun _ : Fin r ↦ (G a)⟦d - t⟧) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hr := ht.isRegularPointTower f
  have h₀ :=
    X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace k
  obtain ⟨m, σ, ha, -, h, -, hc⟩ :=
    exists_isExceptionalFlag_totalExceptional_integral_alongBoundary (i := i) J k ht
      h₀.surjective a
  subst a
  intro _ _ _ _ _ L hL V S hS hT d t r
  refine h.singleDegreeProperty_iff_nonempty_iso_normal k hr 0
    (fun j ↦ (T.totalExceptional j).property) (fun j ↦ ?_) (fun j _ ↦ ?_) L hL S hS hT d t r
  · rw [inv_mk, mk_dual_totalExceptional]
  · have := (hc j).2.1
    exact (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k hr j
      (hc j).2.2.le).mpr (hr.centreResidueDegree_eq_one_of_isAlgClosed k (σ j))

end TauCeti.AlgebraicGeometry.BlowupTower
