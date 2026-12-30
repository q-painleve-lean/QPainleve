/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Integral.Total
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Envelope
public import QPainleve.CategoryTheory.Triangulated.Filtration.Dual.Criterion
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Duality
import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Rational
import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-! # Filtrations of diagrams on a boundary tower -/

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
    (k : Type u) [Field k] [PerfectField k]
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    [HasDerivedCategory.{w} (ModuleCat.{u} k)]

include smooth in
/-- Single-degree tests against the exceptional tails construct the normal
filtration over a perfect field with constant global functions and rational centres.
Each stage coefficient is naturally identified with the
corresponding test on the full diagram. The shifts and ranks may vary
with both the vertex and the blowup. -/
theorem exists_normal_filtration_alongBoundary
    [HasDerivedCategory.{u} (alongBoundary i J).1.Modules]
    (ht : IsClosedPointTower X (alongBoundary i J).2.toTower)
    (h₀ : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X))
    (hdeg : ∀ j, (ht.isRegularPointTower (X ↘ Spec (.of k))).centreResidueDegree k j = 1)
    {K : Type*} [Category* K] (A : K ⥤ DerivedCategory (alongBoundary i J).1.Modules)
    (d : Fin n → ℤ) (t : K → Fin n → ℤ) (r : K → Fin n → ℕ) :
    let M := alongBoundary i J
    let T := M.2.toTower
    letI : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    let F := singleFunctor M.1.Modules (0 : ℤ)
    let G := fun j ↦ F.obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional j).val.pushforwardSubscheme)
    ∀ L : Fin n → InvertibleSheaf M.1, (∀ a, mk (L a) = T.exceptionalTail a) →
      (∀ x a, singleDegreeProperty k (t x a) (r x a)
        ((coevaluationCoefficients k
          (F.obj ((L a).obj ⊗ (T.totalExceptional a).val.pushforwardSubscheme))
          (d a)).obj (A.obj x))) →
      ∃ (V : K ⥤ ComposableArrows (DerivedCategory M.1.Modules) n)
        (W : ∀ x, (V.obj x).DistinguishedFactors),
        Nonempty (V ⋙ (evaluation (Fin (n + 1)) _).obj (Fin.last n) ≅ A) ∧
        (∀ j, Nonempty (A ⋙ coevaluationCoefficients k
          (F.obj ((L j).obj ⊗ (T.totalExceptional j).val.pushforwardSubscheme)) (d j) ≅
            (V ⋙ (evaluation (Fin (n + 1)) _).obj j.succ) ⋙
              coevaluationCoefficients k (G j) (d j))) ∧
        ∀ x, (ofObj G).triangEnvelope.leftOrthogonal (V.obj x).left ∧
          ∀ j, (singleton (G j)).triangEnvelope.leftOrthogonal ((V.obj x).obj j.castSucc) ∧
            singleDegreeProperty k (t x j) (r x j)
              ((coevaluationCoefficients k (G j) (d j)).obj ((V.obj x).obj j.succ)) ∧
            Nonempty ((W x).obj j ≅ ⨁ fun _ : Fin (r x j) ↦ (G j)⟦d j - t x j⟧) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hr := ht.isRegularPointTower f
  intro _ _ F G L hL hA
  let D := fun j ↦ F.obj ((L j).obj ⊗ (T.totalExceptional j).val.pushforwardSubscheme)
  have he (a : Fin n) : (Function.Bijective (algebraMap k (End (G a))) ∧
      ∀ m : ℤ, m ≠ 0 → Subsingleton (G a ⟶ (G a)⟦m⟧)) ∧
      (∀ b, b < a → ∀ m : ℤ, Subsingleton (G b ⟶ (G a)⟦m⟧)) ∧
      ∀ b, HasHomInDegreeZero k (G b) (D a) (if a = b then 1 else 0) := by
    obtain ⟨m, σ, ha, -, h, -, hc⟩ :=
      exists_isExceptionalFlag_totalExceptional_integral_alongBoundary (i := i) J k ht
        h₀ a
    subst a
    let E := fun j ↦ (T.totalExceptional j).val
    have hrat (j : Fin (m + 1)) (_ : 0 ≤ j) :
        ∃ e : projectiveLine k ≅ (residualFactors (E ∘ σ) j).subscheme,
          e.hom.IsOver (Spec (.of k)) := by
      have := (hc j).2.1
      exact (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k hr j
        (hc j).2.2.le).mpr (hdeg (σ j))
    have hj (b) :
        (mk (T.totalExceptional b).property.toInvertibleSheaf)⁻¹ = T.exceptionalClass b := by
      rw [inv_mk, mk_dual_totalExceptional]
    refine ⟨h.bijective_algebraMap_and_subsingleton_hom_shift_normal k hr 0 hrat, ?_,
      fun b ↦ h.hasHomInDegreeZero_exceptionalTail k hr 0 hrat _ (hL _) _ b (hj b)⟩
    intro b hb
    have hv := h.hasHomInDegreeZero_normal_of_le k hr 0 hrat
      (T.totalExceptional b).property b (hj b) hb.le
    rw [ite_eq_right hb.ne'] at hv
    exact hv.subsingleton
  have henv : (ofObj D).triangEnvelope = (ofObj G).triangEnvelope := by
    have heq (Q : Fin n → DerivedCategory M.1.Modules) :
        ofObj (fun j : (Set.univ : Set (Fin n)) ↦ Q j) = ofObj Q := by
      ext Y
      simp [ofObj_iff]
    rw [← heq D, ← heq G]
    exact ht.triangEnvelope_exceptionalTail_eq _ isUpperSet_univ L (fun a _ ↦ hL a)
  exact ComposableArrows.exists_filtration_of_singleDegreeProperty G D k
    (fun j ↦ (he j).1.2) (fun j ↦ (he j).1.1.surjective) (fun i j ↦ (he j).2.1 i)
    henv (fun i j ↦ (he j).2.2 i) A d t r hA

end TauCeti.AlgebraicGeometry.BlowupTower
