/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Separation
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField

/-! # The exceptional components over repeated boundary centres

A centre that is never repeated gives a component of the total exceptional
class. Two consecutive occurrences of a centre give a component of the
difference class. Intervening blowups at other points are allowed.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

/-- The strict transforms of exceptional curves, indexed by the last
occurrences of boundary centres and by consecutive occurrences. -/
structure WithBoundary.HasExceptionalComponents (T : WithBoundary i n Y)
    (J : Fin n → D.IdealSheafData) : Prop where
  /-- The last component meets the boundary at the given centre. -/
  terminal : ∀ a, (∀ b, a < b → J b ≠ J a) →
    HasBoundaryCurve T.boundaryι (J a) (T.toTower.exceptionalClass a)
  /-- The earlier component becomes disjoint from the boundary. -/
  consecutive : ∀ a b, a < b → J b = J a → (∀ c, a < c → c < b → J c ≠ J a) →
    HasBoundaryCurve T.boundaryι ⊤ (T.toTower.exceptionalClass a / T.toTower.exceptionalClass b)

namespace WithBoundary

variable {T : WithBoundary i n Y}

/-- One more blowup leaves the older internal components unchanged, and
replaces a terminal component above the same point by an internal one. -/
theorem HasExceptionalComponents.snoc [IsNoetherian Y] [IsIntegral Y]
    {J : Fin (n + 1) → D.IdealSheafData}
    (h : T.HasExceptionalComponents (J ∘ Fin.castSucc))
    (hJ : ∀ j : Fin n, ∃ q : D, IsClosed ({q} : Set D) ∧
      J j.castSucc = (D.fromSpecResidueField q).ker)
    {p : D} [IsRegularLocalRing (Y.presheaf.stalk (T.boundaryι p))]
    (hp : IsClosed ({p} : Set D))
    (hpC : (D.fromSpecResidueField p).ker.IsEffectiveCartier)
    (hd : ringKrullDim (Y.presheaf.stalk (T.boundaryι p)) = 2)
    (he : J (Fin.last n) = (D.fromSpecResidueField p).ker) :
    (T.snoc _ hpC).HasExceptionalComponents J := by
  constructor
  · intro a
    induction a using Fin.lastCases with
    | last =>
      intro _
      rw [toTower_snoc, exceptionalClass_snoc_last, he]
      exact T.hasBoundaryCurve_exceptional hp hpC hd
    | cast a =>
      intro hl
      have ha := h.terminal a (fun b hb ↦ hl b.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hb))
      obtain ⟨q, hq, hqJ⟩ := hJ a
      have hne := hl (Fin.last n) a.castSucc_lt_last
      rw [he, hqJ, Ne, Scheme.ker_fromSpecResidueField_inj] at hne
      rw [toTower_snoc, exceptionalClass_snoc_castSucc]
      exact ha.snoc_of_notMem hp hpC hd (by
        simp [hqJ, Scheme.support_ker_fromSpecResidueField_of_isClosed hq, hne])
  · intro a b
    induction a using Fin.lastCases with
    | last => exact fun h ↦ (not_lt_of_ge (Fin.le_last _) h).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        intro _ hab hn
        have ha := h.terminal a (fun c hc ↦
          hn c.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hc) c.castSucc_lt_last)
        rw [Function.comp_apply, ← hab, he] at ha
        rw [toTower_snoc, exceptionalClass_snoc_castSucc, exceptionalClass_snoc_last]
        exact ha.snoc_self hp hpC hd
      | cast b =>
        intro hab heq hn
        have ha := h.consecutive a b (Fin.castSucc_lt_castSucc_iff.mp hab) heq
          (fun c hac hcb ↦ hn c.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hac)
            (Fin.castSucc_lt_castSucc_iff.mpr hcb))
        rw [toTower_snoc, exceptionalClass_snoc_castSucc, exceptionalClass_snoc_castSucc,
          ← pullback_div]
        exact ha.snoc_of_notMem hp hpC hd (by simp)

end WithBoundary

/-- On a regular point tower the classes of all successive differences over
one centre, and the final total class, have regular integral representatives. -/
theorem hasExceptionalComponents_alongBoundary [IsClosedImmersion i] [IsNoetherian X]
    [IsIntegral X]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})
    (ht : IsRegularPointTower X (alongBoundary i J).2.toTower) :
    (alongBoundary i J).2.HasExceptionalComponents (fun j ↦ (J j).val) := by
  have hJ : ∀ j, ∃ p : D, IsClosed ({p} : Set D) ∧
      (J j).val = (D.fromSpecResidueField p).ker := by
    induction n with
    | zero => exact fun j ↦ j.elim0
    | succ n ih =>
      let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
      rw [alongBoundary_succ, WithBoundary.toTower_snoc, IsRegularPointTower.snoc_iff] at ht
      obtain ⟨hT, q, hq, _, _, he⟩ := ht
      refine Fin.lastCases ?_ (ih (fun j ↦ J j.castSucc) hT)
      rw [← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal] at he
      have hm : q ∈ (((J (Fin.last n)).val.map T.boundaryι).support : Set _) := by
        rw [he, Scheme.support_ker_fromSpecResidueField_of_isClosed hq]
        exact Set.mem_singleton _
      rw [support_map_of_isClosedImmersion] at hm
      obtain ⟨p, _, rfl⟩ := hm
      refine ⟨p, (Set.ext_iff.mp T.boundaryι.isClosedEmbedding.preimage_closedPoints p).mp hq, ?_⟩
      rw [← comap_map_of_isClosedImmersion_comp (J (Fin.last n)).val T.boundaryι,
        he, ← T.boundaryι.map_ker_fromSpecResidueField, comap_map_of_isClosedImmersion_comp]
  induction n with
  | zero => exact ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ n ih =>
    let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
    obtain ⟨p, hp, he⟩ := hJ (Fin.last n)
    have hpC := he ▸ (J (Fin.last n)).property
    have hl : J (Fin.last n) = ⟨(D.fromSpecResidueField p).ker, hpC⟩ := Subtype.ext he
    rw [alongBoundary_succ, hl] at ht ⊢
    rw [WithBoundary.toTower_snoc, IsRegularPointTower.snoc_iff] at ht
    obtain ⟨hT, q, _, hreg, hdim, hq⟩ := ht
    have eq : T.boundaryι p = q := by
      rw [← Scheme.ker_fromSpecResidueField_inj, ← T.boundaryι.map_ker_fromSpecResidueField,
        Scheme.ker_fromSpecResidueField_eq_vanishingIdeal q]
      exact hq
    subst q
    have : IsNoetherian (alongBoundary i (fun j ↦ J j.castSucc)).1 := T.toTower.isNoetherian
    have : IsIntegral (alongBoundary i (fun j ↦ J j.castSucc)).1 := hT.isIntegral
    exact (ih (fun j ↦ J j.castSucc) hT (fun j ↦ hJ j.castSucc)).snoc
      (fun j ↦ hJ j.castSucc) hp hpC hdim he

end TauCeti.AlgebraicGeometry.BlowupTower
