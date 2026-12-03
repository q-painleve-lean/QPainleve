/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard

import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Reorder

/-!
# Splitting off the first blowup along a boundary

The tail of an ordered boundary tower can be constructed on the blowup of the first
center, using the lifted embedding of the same boundary. This comparison preserves
the projection to the original scheme and the final embedding of the boundary.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData LineBundleClass

universe u

namespace QPainleve.BlowupTower

variable {D X : Scheme.{u}} {i : D ⟶ X} [IsClosedImmersion i]

/-- An ordered boundary tower with first center `A` is the tower of its remaining centers
on the blowup of the image of `A`. The comparison preserves the projection, the
fixed boundary embedding, and the Picard marking with its first exceptional
coordinate assigned to the blowup of `I`. -/
theorem exists_iso_alongBoundary_cons
    (A : {J : D.IdealSheafData // J.IsEffectiveCartier})
    {I : X.IdealSheafData} (hI : A.val.map i = I)
    (j : D ⟶ I.blowup) (hj : j ≫ I.blowupToBase = i)
    {n : ℕ} (J : Fin n → {K : D.IdealSheafData // K.IsEffectiveCartier}) :
    haveI : IsClosedImmersion (j ≫ I.blowupToBase) := hj ▸ inferInstanceAs (IsClosedImmersion i)
    haveI := IsClosedImmersion.of_comp j I.blowupToBase
    ∃ e : (alongBoundary i (Fin.cons A J)).1 ≅ (alongBoundary j J).1,
      e.hom ≫ (alongBoundary j J).2.toTower.toBase ≫ I.blowupToBase =
        (alongBoundary i (Fin.cons A J)).2.toTower.toBase ∧
      (alongBoundary i (Fin.cons A J)).2.boundaryι ≫ e.hom = (alongBoundary j J).2.boundaryι ∧
      ∀ (a : Additive (LineBundleClass X)) (z : ℤ) (x : Fin n → ℤ),
        pullback e.hom ((alongBoundary j J).2.toTower.picardHom
          ((nil.snoc I).picardHom (a, fun _ ↦ z), x)).toMul =
          ((alongBoundary i (Fin.cons A J)).2.toTower.picardHom (a, Fin.cons z x)).toMul := by
  have : IsClosedImmersion (j ≫ I.blowupToBase) := hj ▸ inferInstanceAs (IsClosedImmersion i)
  have := IsClosedImmersion.of_comp j I.blowupToBase
  induction n with
  | zero =>
    let T := WithBoundary.nil i
    have heq : I.comap (Iso.refl X).hom = A.val.map T.boundaryι := by
      simpa only [T, WithBoundary.boundaryι_nil, Iso.refl_hom, comap_id] using hI.symm
    let e := blowupIso (Iso.refl X) heq.symm
    have he : e.hom ≫ I.blowupToBase = (A.val.map T.boundaryι).blowupToBase := by simp [e]
    have hproj : (T.snoc A.val A.property).boundaryι ≫ e.hom ≫ I.blowupToBase = i := by
      rw [he, WithBoundary.boundaryι_snoc_blowupToBase, WithBoundary.boundaryι_nil]
    rw [alongBoundary_succ i, alongBoundary_zero i, alongBoundary_zero j,
      Fin.last_zero, Fin.cons_zero]
    simp only [WithBoundary.toTower_nil, WithBoundary.toTower_snoc, toBase_snoc, toBase_nil,
      Category.id_comp, Category.comp_id, picardHom_nil]
    refine ⟨e, he, I.blowup_hom_ext ?_ ?_, ?_⟩
    · simpa only [Category.assoc, WithBoundary.boundaryι_nil, hj] using hproj
    · rw [Category.assoc, hproj, ← hI, comap_map_of_isClosedImmersion]
      exact A.property
    · intro a z x
      simp only [picardHom_snoc_apply_toMul, picardHom_nil, Fin.last_zero, Fin.cons_zero,
        pullback_mul, pullback_comp, he, pullback_zpow, e,
        pullback_blowupExceptionalClass I (Iso.refl X) heq]
      rfl
  | succ n ih =>
    let K := fun k : Fin n ↦ J k.castSucc
    have hprefix : (fun k : Fin (n + 1) ↦
        (Fin.cons A J : Fin (n + 2) → {K : D.IdealSheafData // K.IsEffectiveCartier})
          k.castSucc) = Fin.cons A K := by
      funext k
      refine Fin.cases ?_ (fun l ↦ ?_) k
      · simp
      · simp [K, Fin.castSucc_succ]
    -- Lift the comparison on the prefixes through the matching last centers.
    obtain ⟨e, he, hb, hpic⟩ := ih K
    rw [alongBoundary_succ i, alongBoundary_succ j, hprefix, Fin.cons_last]
    dsimp only
    let T := (alongBoundary i (Fin.cons A K)).2
    let U := (alongBoundary j K).2
    let B := J (Fin.last n)
    have hb' : T.boundaryι ≫ e.hom = (Iso.refl D).hom ≫ U.boundaryι := by simpa using hb
    have hB : B.val.comap (Iso.refl D).hom = B.val := by simp
    have hcenter : (B.val.map U.boundaryι).comap e.hom = B.val.map T.boundaryι :=
      T.comap_center_eq B.val e (Iso.refl D) hb' B.val hB
    let e' := blowupIso e hcenter.symm
    have he' : e'.hom ≫ (B.val.map U.boundaryι).blowupToBase =
        (B.val.map T.boundaryι).blowupToBase ≫ e.hom := blowupIso_hom_blowupToBase _ _
    refine ⟨e', ?_, ?_, ?_⟩
    · simp only [WithBoundary.toTower_snoc, toBase_snoc]
      calc
        _ = (B.val.map T.boundaryι).blowupToBase ≫ e.hom ≫ U.toTower.toBase ≫
            I.blowupToBase := (reassoc_of% he') _
        _ = _ := congrArg ((B.val.map T.boundaryι).blowupToBase ≫ ·) he
    · simpa only [Iso.refl_hom, Category.id_comp] using
        T.boundaryι_snoc_blowupIso_hom B.val e (Iso.refl D) hb' B.val hB B.property B.property
    · -- The prefix classes pull back by induction, and the newest exceptional classes match.
      intro a z x
      have hx : (fun k : Fin (n + 1) ↦ Fin.cons (α := fun _ ↦ ℤ) z x k.castSucc) =
          Fin.cons (α := fun _ ↦ ℤ) z (fun k : Fin n ↦ x k.castSucc) := by
        funext k
        refine Fin.cases ?_ (fun l ↦ ?_) k
        · simp
        · simp [Fin.castSucc_succ]
      simp only [WithBoundary.toTower_snoc, picardHom_snoc_apply_toMul, Fin.cons_last,
        pullback_mul, pullback_zpow, hx]
      have hE := pullback_blowupExceptionalClass _ _ hcenter
      rw [pullback_comp, he', ← pullback_comp, hpic, hE]

/-- A center disjoint from its predecessors can be split off as the first blowup.
The remaining centers keep their original order, and the isomorphism preserves
the projection, strict boundary and Picard marking. -/
theorem exists_iso_alongBoundary_split_at {n : ℕ}
    (J : Fin (n + 1) → {K : D.IdealSheafData // K.IsEffectiveCartier}) (k : Fin (n + 1))
    (hd : ∀ l < k, Disjoint ((J l).val.support : Set D) ((J k).val.support : Set D))
    {I : X.IdealSheafData} (hI : (J k).val.map i = I)
    (j : D ⟶ I.blowup) (hj : j ≫ I.blowupToBase = i) :
    haveI : IsClosedImmersion (j ≫ I.blowupToBase) := hj ▸ inferInstanceAs (IsClosedImmersion i)
    haveI := IsClosedImmersion.of_comp j I.blowupToBase
    let A := alongBoundary i J
    let B := alongBoundary j (J ∘ k.succAbove)
    ∃ e : A.1 ≅ B.1,
      e.hom ≫ B.2.toTower.toBase ≫ I.blowupToBase = A.2.toTower.toBase ∧
      A.2.boundaryι ≫ e.hom = B.2.boundaryι ∧
      ∀ (a : Additive (LineBundleClass X)) (x : Fin (n + 1) → ℤ),
        pullback e.hom (B.2.toTower.picardHom
          ((nil.snoc I).picardHom (a, fun _ ↦ x k), x ∘ k.succAbove)).toMul =
          (A.2.toTower.picardHom (a, x)).toMul := by
  have : IsClosedImmersion (j ≫ I.blowupToBase) := hj ▸ inferInstanceAs (IsClosedImmersion i)
  have := IsClosedImmersion.of_comp j I.blowupToBase
  have hmove := exists_iso_alongBoundary_move_to_front (i := i) J k hd
  dsimp only at hmove
  rw [Fin.comp_cons J k k.succAbove] at hmove
  obtain ⟨e, he, heb, hep⟩ := hmove
  obtain ⟨f, hf, hfb, hfp⟩ := exists_iso_alongBoundary_cons (J k) hI j hj (J ∘ k.succAbove)
  refine ⟨e ≪≫ f, ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hf, he]
  · simpa only [Iso.trans_hom, ← Category.assoc, heb] using hfb
  · intro a x
    have hx : Fin.cons (x k) (x ∘ k.succAbove) = x ∘ Fin.cons k k.succAbove :=
      (Fin.comp_cons x k k.succAbove).symm
    rw [Iso.trans_hom, ← pullback_comp, hfp, hx, hep]

end QPainleve.BlowupTower
