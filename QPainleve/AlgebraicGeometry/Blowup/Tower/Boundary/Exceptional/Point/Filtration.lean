/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Point.Coefficients
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Filtration

/-! # A normal filtration of the coevaluation fibre of a point -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory DerivedCategory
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
/-- Suppose the total intersections with the inverse line are positive and
weakly decreasing at repeated centres. The fibre of the nonzero point
coevaluation then admits a filtration with the stated left orthogonality.
At each stage the coefficient has degree zero and rank the corresponding
intersection. The factor is a sum of that many shifted normal sheaves. -/
theorem exists_coevaluation_normal_filtration_alongBoundary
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
    let G := fun j ↦ F.obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional j).val.pushforwardSubscheme)
    (∀ a b, a ≤ b → (J a).val = (J b).val → q b ≤ q a) → (∀ b, 0 < q b) →
    ∃ (A : DerivedCategory M.1.Modules) (π : A ⟶ P) (δ : P ⟶ H⟦(2 : ℤ)⟧)
        (ω : H⟦(2 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk π δ ω ∈ distTriang _ ∧ (singleton H).triangEnvelope.leftOrthogonal A ∧
      δ ≠ 0 ∧ singleDegreeProperty k 0 1 ((coevaluationCoefficients k H 2).obj P) ∧
      ∃ (V : ComposableArrows (DerivedCategory M.1.Modules) n) (W : V.DistinguishedFactors),
        Nonempty (V.right ≅ A) ∧ (ofObj G).triangEnvelope.leftOrthogonal V.left ∧
        ∀ j, (singleton (G j)).triangEnvelope.leftOrthogonal (V.obj j.castSucc) ∧
          singleDegreeProperty k 0 (q j).toNat
            ((coevaluationCoefficients k (G j) 1).obj (V.obj j.succ)) ∧
          Nonempty (W.obj j ≅ ⨁ fun _ : Fin (q j).toNat ↦ (G j)⟦(1 : ℤ)⟧) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsIntegral X := rational.isIntegral_of_smooth
  intro _ _ F P H q G hm hpos
  obtain ⟨A, π, δ, ω, hT, hA, hδ, hP, hQ⟩ :=
    exists_coevaluation_singleDegreeProperty_alongBoundary i J k ht p hp D
  refine ⟨A, π, δ, ω, hT, hA, hδ, hP, ?_⟩
  choose L hL using fun a ↦ mk_surjective (T.exceptionalTail a)
  have hc (a : Fin n) : singleDegreeProperty k 0 (q a).toNat
      ((coevaluationCoefficients k
        (F.obj ((L a).obj ⊗ (T.totalExceptional a).val.pushforwardSubscheme)) 1).obj A) := by
    let I := (T.totalExceptional a).val
    let N := (InvertibleSheaf.pullback I.subschemeι).obj (L a)
    let B := (InvertibleSheaf.toFiniteLocallyFree M.1).obj (L a)
    let u := F.mapIso (I.tensorPushforwardSubschemeIso B ≪≫ (pushforward I.subschemeι).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι B) ≪≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι (L a))).symm))
    have hx := hQ a (fun b hb c hc hbc ↦ hm b c hbc (hb.2.trans hc.2.symm))
      (fun b _ ↦ hpos b) N (by rw [← hL, pullback_mk])
    rw [singleDegreeProperty_coevaluationCoefficients_iff] at hx ⊢
    let e (d : ℤ) := Linear.homCongr k (Iso.refl A) ((shiftFunctor _ d).mapIso u)
    exact ⟨fun d hd ↦ (e d).toEquiv.subsingleton_congr.mpr (hx.1 d hd),
      (Module.Finite.equiv_iff (e _)).mpr hx.2.1, (e _).finrank_eq.trans hx.2.2⟩
  obtain ⟨V, W, ⟨e⟩, -, hV⟩ := exists_normal_filtration_alongBoundary i J k ht
    ((Functor.const (Discrete Unit)).obj A) (fun _ ↦ 1) (fun _ _ ↦ 0)
    (fun _ a ↦ (q a).toNat) L hL (fun _ ↦ hc)
  let x : Discrete Unit := ⟨()⟩
  refine ⟨V.obj x, W x, ⟨e.app x⟩, (hV x).1, fun j ↦ ⟨((hV x).2 j).1, ((hV x).2 j).2.1, ?_⟩⟩
  simpa only [sub_zero] using ((hV x).2 j).2.2

end TauCeti.AlgebraicGeometry.BlowupTower
