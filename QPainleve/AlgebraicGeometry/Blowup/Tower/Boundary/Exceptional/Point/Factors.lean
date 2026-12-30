/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.SingleDegree
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Point.Coefficients

/-! # Normal factors of the coevaluation of a point -/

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
/-- A single coevaluation determines all normal factors of every adapted filtration. -/
theorem exists_coevaluation_iso_normal_alongBoundary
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
        let G := fun j ↦ F.obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
          (T.totalExceptional j).val.pushforwardSubscheme)
        ∀ {V : ComposableArrows (DerivedCategory M.1.Modules) n}, (V.right ≅ A) →
          ∀ W : V.DistinguishedFactors,
          (∀ j, (singleton (G j)).triangEnvelope (W.obj j)) →
          (ofObj fun B : InvertibleSheaf X ↦
            F.obj ((InvertibleSheaf.pullback T.toBase).obj B).obj).triangEnvelope V.left →
          Nonempty (W.obj a ≅ ⨁ fun _ : Fin (q a).toNat ↦ (G a)⟦(1 : ℤ)⟧) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have : IsIntegral X := rational.isIntegral_of_smooth
  intro _ _ F P H q
  obtain ⟨A, π, δ, ω, hT, hA, hδ, hP, hQ⟩ :=
    exists_coevaluation_singleDegreeProperty_alongBoundary i J k ht p hp D
  refine ⟨A, π, δ, ω, hT, hA, hδ, hP, ?_⟩
  intro a S hm hpos G V e W hW htor
  let I := (T.totalExceptional a).val
  obtain ⟨L, hL⟩ := mk_surjective (LineBundleClass.pullback I.subschemeι (T.exceptionalTail a))
  have h := singleDegreeProperty_iff_nonempty_iso_normal_alongBoundary i J k ht a L hL W hW htor
    1 0 (q a).toNat
  rw [sub_zero] at h
  exact h.mp ((singleDegreeProperty k 0 (q a).toNat).prop_of_iso
    ((coevaluationCoefficients k (F.obj ((pushforward I.subschemeι).obj L.obj)) 1).mapIso e.symm)
    (hQ a hm hpos L hL))

end TauCeti.AlgebraicGeometry.BlowupTower
