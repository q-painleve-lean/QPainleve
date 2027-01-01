/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Intertwiner
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational
import TauCeti.CategoryTheory.Functor.Basic

/-! # Comparing iterated pullbacks of relative difference connections -/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

section

variable {X Y Z : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {υ : Z ⟶ Z}
    {I : X.IdealSheafData}
    (p : Y ⟶ X) (q : Z ⟶ Y) {r : Z ⟶ X}
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = υ ≫ q)
    {υ' : Z ⟶ Z} (hυ : υ = υ') (hr : r ≫ σ = υ' ≫ r) (w : q ≫ p = r)
    (E F : RelativeDifferenceConnection σ I)

include hυ w in
/-- Compare existence of a horizontal isomorphism through a factorization of the
base change. The two presentations may have different defining ideals. -/
theorem nonempty_iso_pullback_pullback_iff :
    Nonempty ((pullback q hq (I.comap p)).obj ((pullback p hp I).obj E) ≅
      (pullback q hq (I.comap p)).obj ((pullback p hp I).obj F)) ↔
    Nonempty ((pullback r hr I).obj E ≅ (pullback r hr I).obj F) := by
  subst υ' r
  let e := enlargeEquivOfComplEq υ (I := (I.comap p).comap q)
    (J := I.comap (q ≫ p)) (by rw [Scheme.IdealSheafData.comap_comp])
  let i := pullbackComp p q hp hq I
  rw [← e.fullyFaithfulFunctor.nonempty_iso_obj_iff]
  simp only [e, enlargeEquivOfComplEq_functor]
  exact (Iso.isoCongr (i.app E) (i.app F)).nonempty_congr

end

section

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}

private theorem isEquivalence_pullback_comp (p : Y ⟶ X) (q : X ⟶ Y)
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = σ ≫ q) (w : q ≫ p = 𝟙 X)
    (I : X.IdealSheafData) :
    (pullback p hp I ⋙ pullback q hq (I.comap p)).IsEquivalence := by
  let a := enlargeEquivOfComplEq σ (I := (I.comap p).comap q) (J := I.comap (q ≫ p))
    (by rw [Scheme.IdealSheafData.comap_comp])
  suffices ((pullback p hp I ⋙ pullback q hq (I.comap p)) ⋙ a.functor).IsEquivalence from
    Functor.isEquivalence_of_comp_right _ a.functor
  rw [enlargeEquivOfComplEq_functor, Functor.assoc,
    Functor.isEquivalence_iff_of_iso (pullbackComp p q hp hq I)]
  suffices ∀ (r : X ⟶ X) (hr : r ≫ σ = σ ≫ r), r = 𝟙 X →
      (pullback r hr I).IsEquivalence from this _ _ w
  intro r hr hr'
  subst r
  let b := enlargeEquivOfComplEq σ (I := I.comap (𝟙 X)) (J := I)
    (by rw [Scheme.IdealSheafData.comap_id])
  suffices (pullback (𝟙 X) hr I ⋙ b.functor).IsEquivalence from
    Functor.isEquivalence_of_comp_right _ b.functor
  rw [enlargeEquivOfComplEq_functor]
  exact Functor.isEquivalence_of_iso (pullbackId σ I).symm

/-- Pullback along an equivariant isomorphism of schemes is an equivalence of
categories of relative difference connections. -/
instance isEquivalence_pullback (p : Y ⟶ X) [IsIso p] (e : p ≫ σ = τ ≫ p) :
    (pullback p e I).IsEquivalence := by
  have he : inv p ≫ τ = σ ≫ inv p := by
    rw [← cancel_mono p, Category.assoc, ← e, IsIso.inv_hom_id_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  let F := pullback p e I
  let G := pullback (inv p) he (I.comap p)
  let H := pullback p e ((I.comap p).comap (inv p))
  have := isEquivalence_pullback_comp p (inv p) e he (IsIso.inv_hom_id p) I
  have := isEquivalence_pullback_comp (inv p) p he e (IsIso.hom_inv_id p) (I.comap p)
  have := Functor.Faithful.of_comp F G
  have : H.Faithful := by
    unfold H
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    infer_instance
  have := Functor.Faithful.of_comp G H
  have := Functor.Full.of_comp_faithful G H
  exact { full := Functor.Full.of_comp_faithful F G
          essSurj := Functor.essSurj_of_comp_fully_faithful F G }

/-- Pullback by an equivariant isomorphism of schemes preserves and reflects
isomorphism of relative difference connections. -/
@[simp] theorem nonempty_iso_pullback_iff_of_isIso (p : Y ⟶ X) [IsIso p] (e : p ≫ σ = τ ≫ p)
    (E F : RelativeDifferenceConnection σ I) :
    Nonempty ((pullback p e I).obj E ≅ (pullback p e I).obj F) ↔ Nonempty (E ≅ F) :=
  (Functor.FullyFaithful.ofFullyFaithful (pullback p e I)).nonempty_iso_obj_iff

end

variable {X Y Z : Scheme.{u}} [IsIntegral Z] {σ : X ⟶ X} {τ : Y ⟶ Y} {υ υ' : Z ≅ Z}
    {I : X.IdealSheafData}
    (p : Y ⟶ X) (q : Z ⟶ Y) {r : Z ⟶ X}
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = υ.hom ≫ q)
    (hυ : υ = υ') (hr : r ≫ σ = υ'.hom ≫ r) (w : q ≫ p = r)
    (E : RelativeDifferenceConnection σ I)
    [Nonempty ((I.comap p).comap q).support.compl]
    [Nonempty (I.comap r).support.compl]

include hυ w in
/-- The invariant degree condition on the final curve is independent of whether the
connection is pulled back in one or two steps. The intermediate schemes need not
be curves or integral. -/
theorem hasNonpositiveInvariantDegrees_pullback_pullback_iff
    (k : Type u) [Field k] [Z.Over (Spec (.of k))]
    [IsLocallyNoetherian Z] [IsNormalScheme Z] (hZ : topologicalKrullDim Z ≤ 1) :
    ((toRational υ _).obj ((pullback q hq (I.comap p)).obj
      ((pullback p hp I).obj E))).HasNonpositiveInvariantDegrees k hZ ↔
      ((toRational υ' _).obj ((pullback r hr I).obj E)).HasNonpositiveInvariantDegrees k hZ := by
  subst υ' r
  let i := enlargeToRationalIso υ ((I.comap p).comap q)
    (J := I.comap (q ≫ p)) (by rw [Scheme.IdealSheafData.comap_comp])
  exact RationalDifferenceConnection.hasNonpositiveInvariantDegrees_iff_of_iso k hZ
    ((i.app _).symm ≪≫ (toRational υ _).mapIso ((pullbackComp p q hp hq I).app E))

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
