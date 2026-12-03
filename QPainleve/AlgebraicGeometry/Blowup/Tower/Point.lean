/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import QPainleve.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import QPainleve.AlgebraicGeometry.Blowup.Point.Fiber
import QPainleve.AlgebraicGeometry.Blowup.Integral
import QPainleve.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.Blowup.Smooth
import QPainleve.AlgebraicGeometry.CartierDivisor.Support
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Towers of closed point blowups

A tower of closed point blowups has a reduced closed point as its center on each
intermediate scheme. The final scheme is again an integral smooth surface when the
base is one. In a tower built along a fixed boundary, closed point centers on the
boundary give closed point centers on each current surface.
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace QPainleve.BlowupTower

variable {D X Y Z : Scheme.{u}} {m n : ℕ}

/-- Every center of the tower is the reduced subscheme of a closed point of the current scheme. -/
inductive IsClosedPointTower (X : Scheme.{u}) :
    {n : ℕ} → {Y : Scheme.{u}} → BlowupTower X n Y → Prop
  /-- There are no centers in the empty tower. -/
  | nil : IsClosedPointTower X .nil
  /-- Append the blowup of a reduced closed point of the current scheme. -/
  | snoc {n : ℕ} {Y : Scheme.{u}} {T : BlowupTower X n Y} {I : Y.IdealSheafData}
      (hT : IsClosedPointTower X T) (p : Y)
      (hp : IsClosed ({p} : Set Y)) (hI : I = (Y.fromSpecResidueField p).ker) :
      IsClosedPointTower X (T.snoc I)

namespace IsClosedPointTower

variable {T : BlowupTower X n Y}

/-- A nonempty point tower consists of a point tower followed by the blowup of a reduced
closed point. -/
theorem snoc_iff {I : Y.IdealSheafData} :
    IsClosedPointTower X (T.snoc I) ↔
      IsClosedPointTower X T ∧
        ∃ p : Y, IsClosed ({p} : Set Y) ∧ I = (Y.fromSpecResidueField p).ker := by
  constructor
  · have step {d : ℕ} {W : Scheme.{u}} {S : BlowupTower X d W}
        (hS : IsClosedPointTower X S) :
        match S with
        | .nil => IsClosedPointTower X .nil
        | .snoc U J => IsClosedPointTower X U ∧
            ∃ p, IsClosed ({p} : Set _) ∧ J = (Scheme.fromSpecResidueField _ p).ker := by
      cases hS with
      | nil => exact .nil
      | snoc hU p hp hJ => exact ⟨hU, p, hp, hJ⟩
    exact fun h ↦ step h
  · rintro ⟨hT, p, hp, hI⟩
    exact hT.snoc p hp hI

/-- The closed point whose reduced ideal is the last center of a point blowup tower. -/
noncomputable def lastCenter {I : Y.IdealSheafData} (hT : IsClosedPointTower X (T.snoc I)) :
    {p : Y // IsClosed ({p} : Set Y) ∧ I = (Y.fromSpecResidueField p).ker} :=
  ⟨(snoc_iff.mp hT).2.choose, (snoc_iff.mp hT).2.choose_spec⟩

/-- A closed point presenting the last center is uniquely determined by its ideal. -/
theorem lastCenter_eq {I : Y.IdealSheafData} (hT : IsClosedPointTower X (T.snoc I))
    (p : Y) (hp : IsClosed ({p} : Set Y)) (hI : I = (Y.fromSpecResidueField p).ker) :
    (lastCenter hT).val = p := by
  let q := lastCenter hT
  have h := congrArg (fun J : Y.IdealSheafData ↦ (J.support : Set Y))
    (q.property.2.symm.trans hI)
  simpa [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, q.property.1.closure_eq,
    hp.closure_eq] using h

/-- A concatenated tower has closed point centers exactly when both of its parts do. -/
theorem append_iff {U : BlowupTower Y m Z} :
    IsClosedPointTower X (T.append U) ↔ IsClosedPointTower X T ∧ IsClosedPointTower Y U := by
  induction U with
  | nil => simp only [append_nil, IsClosedPointTower.nil, and_true]
  | snoc U I ih => simp only [append_snoc, snoc_iff, ih, and_assoc]

/-- Two consecutive towers of closed point blowups give a tower of closed point blowups. -/
protected theorem append {U : BlowupTower Y m Z} (hT : IsClosedPointTower X T)
    (hU : IsClosedPointTower Y U) : IsClosedPointTower X (T.append U) :=
  append_iff.mpr ⟨hT, hU⟩

/-- A tower of closed point blowups preserves smoothness of relative dimension two. -/
theorem smoothOfRelativeDimension {k : Type u} [Field k] [PerfectField k]
    (hT : IsClosedPointTower X T) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    SmoothOfRelativeDimension 2 (T.toBase ≫ f) := by
  induction hT with
  | nil => simpa
  | @snoc _ W S I _ p hp hI ih =>
    subst I
    have := ih
    rw [toBase_snoc, Category.assoc, W.ker_fromSpecResidueField_eq_vanishingIdeal]
    exact Scheme.IdealSheafData.smoothOfRelativeDimension_blowup_closed_point (S.toBase ≫ f) hp

/-- The projection from a tower of blowups at closed points is a modification.
The base has at least two points, so each center on the succeeding models has dense complement. -/
theorem isModification [IsLocallyNoetherian X] [IrreducibleSpace X] [Nontrivial X]
    (hT : IsClosedPointTower X T) : IsModification T.toBase := by
  induction hT with
  | nil =>
    rw [toBase_nil]
    infer_instance
  | @snoc _ W V I _ x hx hI ih =>
    have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian V.toBase
    have : IrreducibleSpace W := (IsModification.birational V.toBase).irreducibleSpace
    have : Nontrivial W := V.toBase.surjective.nontrivial
    have := I.isModification_blowupToBase_of_closedPoint hx hI
    rw [toBase_snoc]
    infer_instance

/-- Closed-point blowups preserve integrality on a nontrivial integral Noetherian scheme. -/
theorem isIntegral [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) (hX : Nontrivial X) : IsIntegral Y := by
  let := hX
  suffices IsIntegral Y ∧ Nontrivial Y from this.1
  induction hT with
  | nil => exact ⟨inferInstance, inferInstance⟩
  | @snoc _ W S I _ p hp hI ih =>
    have := ih.1
    have := ih.2
    have := S.isNoetherian
    have h : (I.support.compl : Set W).Nonempty :=
      hI ▸ W.nonempty_compl_support_ker_fromSpecResidueField hp
    have := I.isModification_blowupToBase_of_closedPoint hp hI
    exact ⟨I.isIntegral_blowup_of_nonempty_compl_support h.to_subtype,
      I.blowupToBase.surjective.nontrivial⟩

/-- The projection of a tower of closed point blowups of a smooth surface over a perfect field
is surjective. -/
theorem surjective {k : Type u} [Field k] [PerfectField k]
    (hT : IsClosedPointTower X T) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 2 f] :
    Surjective T.toBase := by
  induction hT with
  | nil => simpa only [toBase_nil] using (inferInstance : Surjective (𝟙 X))
  | @snoc _ W S I hS p hp hI ih =>
    subst I
    have := ih
    let g := S.toBase ≫ f
    have : SmoothOfRelativeDimension 2 g := hS.smoothOfRelativeDimension f
    have := (g.surjective_and_centre_blowupToBase_of_closedPoint hp).1
    rw [toBase_snoc]
    infer_instance

/-- Pullback along a closed-point blowup tower preserves effective Cartier divisors. -/
theorem isEffectiveCartier_totalTransform [IsIntegral X] [IsNoetherian X]
    (hT : IsClosedPointTower X T) (hX : Nontrivial X) {D : X.IdealSheafData}
    (hD : D.IsEffectiveCartier) : (D.comap T.toBase).IsEffectiveCartier := by
  have : IsIntegral Y := hT.isIntegral hX
  let := hX
  have := hT.isModification
  exact hD.comap_of_isDominant T.toBase

end IsClosedPointTower

/-- Transport along a tower lift preserves the closed point condition at every stage. -/
theorem IsLift.isClosedPointTower {W : Scheme.{u}} {T : BlowupTower X n Y} {U : BlowupTower Z n W}
    {e : X ≅ Z} {g : Y ≅ W} (h : IsLift e T U g) (hT : IsClosedPointTower X T) :
    IsClosedPointTower Z U := by
  induction hT generalizing W with
  | nil => cases U; exact .nil
  | @snoc m Y T I hT p hp hI ih =>
    cases U with
    | snoc U J =>
      obtain ⟨f, hf, hJ, -⟩ := IsLift.snoc_iff.mp h
      have hcomap : I.comap f.inv = J := by
        rw [← hJ, ← Scheme.IdealSheafData.comap_comp, f.inv_hom_id, Scheme.IdealSheafData.comap_id]
      obtain ⟨q, hq, -, hqJ⟩ :=
        f.inv.exists_comap_ker_fromSpecResidueField_of_isIso_morphismRestrict p hp ⊤ (by simp)
      exact (ih hf).snoc q hq (hcomap.symm.trans (hI ▸ hqJ))

/-- A boundary tower whose prescribed centers are reduced closed points of the boundary is a
tower of reduced closed point blowups on the successive ambient schemes. -/
theorem isClosedPointTower_alongBoundary (i : D ⟶ X) [IsClosedImmersion i]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})
    (hJ : ∀ j, ∃ p : D, IsClosed ({p} : Set D) ∧ (J j).val = (D.fromSpecResidueField p).ker) :
    IsClosedPointTower X (alongBoundary i J).2.toTower := by
  induction n with
  | zero =>
    have heq := congrArg
      (fun P : Σ W, WithBoundary i 0 W ↦ IsClosedPointTower X P.2.toTower)
      (alongBoundary_zero i J)
    refine heq.mpr ?_
    simpa only [WithBoundary.toTower_nil] using (IsClosedPointTower.nil (X := X))
  | succ d ih =>
    let U := alongBoundary i (fun j : Fin d ↦ J j.castSucc)
    let T := U.2
    obtain ⟨p, hp, hcenter⟩ := hJ (Fin.last d)
    have hclosed : IsClosed ({T.boundaryι p} : Set U.1) := by
      simpa using T.boundaryι.isClosedEmbedding.isClosedMap _ hp
    have hmap :
        (J (Fin.last d)).val.map T.boundaryι =
          (U.1.fromSpecResidueField (T.boundaryι p)).ker := by
      rw [hcenter, T.boundaryι.map_ker_fromSpecResidueField]
    have heq := congrArg
      (fun P : Σ W, WithBoundary i (d + 1) W ↦ IsClosedPointTower X P.2.toTower)
      (alongBoundary_succ i J)
    refine heq.mpr ?_
    simp only [WithBoundary.toTower_snoc]
    exact (ih (fun j ↦ J j.castSucc) (fun j ↦ hJ j.castSucc)).snoc _ hclosed hmap

end QPainleve.BlowupTower
