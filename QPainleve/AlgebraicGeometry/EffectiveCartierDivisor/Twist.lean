/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Inclusion
public import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Twisting a line bundle by a Cartier divisor

Canceling the invertible Cartier ideal against its dual identifies
maps `M(-D) ⟶ W` with maps `M ⟶ W(D)`. The cancellation uses the evaluation
of the ideal sheaf against its dual.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- Evaluation of the dual of an invertible ideal on that ideal. -/
def IsEffectiveCartier.dualTensorIdealIso (hI : I.IsEffectiveCartier) :
    hI.toInvertibleSheaf.dual.obj ⊗ I.sheaf ≅ 𝟙_ X.Modules :=
  let L := hI.toInvertibleSheaf
  (L.dual.obj ◁ᵢ eqToIso hI.toInvertibleSheaf_obj.symm) ≪≫
    β_ L.dual.obj L.obj ≪≫ L.evaluationDualIso

/-- The forward map evaluates the dual after identifying the Cartier ideal. -/
theorem IsEffectiveCartier.dualTensorIdealIso_hom (hI : I.IsEffectiveCartier) :
    hI.dualTensorIdealIso.hom =
      (hI.toInvertibleSheaf.dual.obj ◁ eqToHom hI.toInvertibleSheaf_obj.symm) ≫
        (β_ _ _).hom ≫ hI.toInvertibleSheaf.evaluationDualIso.hom := by rfl

/-- The inverse map identifies the ideal after inverse evaluation and braiding. -/
theorem IsEffectiveCartier.dualTensorIdealIso_inv (hI : I.IsEffectiveCartier) :
    hI.dualTensorIdealIso.inv =
      (hI.toInvertibleSheaf.evaluationDualIso.inv ≫ (β_ _ _).inv) ≫
        (hI.toInvertibleSheaf.dual.obj ◁ eqToHom hI.toInvertibleSheaf_obj) := by rfl

/-- Cancelling the ideal against the positive twist on a module. -/
def IsEffectiveCartier.positiveTwistIdealIso (hI : I.IsEffectiveCartier) (M : X.Modules) :
    (M ⊗ hI.toInvertibleSheaf.dual.obj) ⊗ I.sheaf ≅ M :=
  α_ _ _ _ ≪≫ (M ◁ᵢ hI.dualTensorIdealIso) ≪≫ ρ_ M

/-- The forward map reassociates and evaluates the dual on the Cartier ideal. -/
theorem IsEffectiveCartier.positiveTwistIdealIso_hom (hI : I.IsEffectiveCartier)
    (M : X.Modules) :
    (hI.positiveTwistIdealIso M).hom =
      (α_ M _ _).hom ≫ M ◁ hI.dualTensorIdealIso.hom ≫ (ρ_ M).hom :=
  by rfl

/-- The inverse map inserts the dual and the Cartier ideal by inverse evaluation. -/
theorem IsEffectiveCartier.positiveTwistIdealIso_inv (hI : I.IsEffectiveCartier)
    (M : X.Modules) :
    (hI.positiveTwistIdealIso M).inv =
      (ρ_ M).inv ≫ M ◁ hI.dualTensorIdealIso.inv ≫ (α_ M _ _).inv :=
  by simp [positiveTwistIdealIso]

/-- Cancelling the positive twist commutes with module morphisms. -/
@[reassoc]
theorem IsEffectiveCartier.positiveTwistIdealIso_hom_naturality (hI : I.IsEffectiveCartier)
    {M N : X.Modules} (f : M ⟶ N) :
    f ▷ hI.toInvertibleSheaf.dual.obj ▷ I.sheaf ≫ (hI.positiveTwistIdealIso N).hom =
      (hI.positiveTwistIdealIso M).hom ≫ f := by
  rw [positiveTwistIdealIso_hom, positiveTwistIdealIso_hom, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc, Category.assoc]

/-- Cancel the Cartier ideal against its dual in the twist `W(D)(-D)`. -/
def IsEffectiveCartier.tensorDualCancelIso (hI : I.IsEffectiveCartier) (W : InvertibleSheaf X) :
    (W.tensorProduct hI.toInvertibleSheaf.dual).obj ⊗ I.sheaf ≅ W.obj :=
  let L := hI.toInvertibleSheaf
  (tensorRight I.sheaf).mapIso (InvertibleSheaf.tensorProductObjIso W L.dual) ≪≫
    hI.positiveTwistIdealIso W.obj

/-- Cancellation for line bundles factors through cancellation on the underlying module. -/
theorem IsEffectiveCartier.tensorDualCancelIso_eq (hI : I.IsEffectiveCartier)
    (W : InvertibleSheaf X) :
    hI.tensorDualCancelIso W =
      (tensorRight I.sheaf).mapIso (W.tensorProductObjIso hI.toInvertibleSheaf.dual) ≪≫
        hI.positiveTwistIdealIso W.obj := by rfl

/-- Tensoring `𝒪_X(D)^{⊗(n + 1)}` with the Cartier ideal `𝒪_X(-D)` cancels one copy of
`𝒪_X(D)`. -/
def IsEffectiveCartier.tensorPowSuccIdealIso (hI : I.IsEffectiveCartier) (n : ℕ) :
    (TauCeti.tensorPow hI.toInvertibleSheaf.dual (n + 1)).obj ⊗ I.sheaf ≅
      (TauCeti.tensorPow hI.toInvertibleSheaf.dual n).obj :=
  let D := hI.toInvertibleSheaf.dual
  let C := TauCeti.tensorPow D n
  let e : (TauCeti.tensorPow D (n + 1)).obj ≅ (C.tensorProduct D).obj :=
    eqToIso (InvertibleSheaf.tensorPow_obj D (n + 1)) ≪≫
      (TauCeti.tensorPowSuccIso D.obj n).symm ≪≫
      (tensorRight D.obj).mapIso (eqToIso (InvertibleSheaf.tensorPow_obj D n).symm) ≪≫
      (C.tensorProductObjIso D).symm
  (tensorRight I.sheaf).mapIso e ≪≫ hI.tensorDualCancelIso C

/-- Tensoring `L((n + 1)D)` with the Cartier ideal gives `L(nD)`. -/
def IsEffectiveCartier.tensorProductTensorPowSuccIdealIso (hI : I.IsEffectiveCartier)
    (L : InvertibleSheaf X) (n : ℕ) :
    (L.tensorProduct (TauCeti.tensorPow hI.toInvertibleSheaf.dual (n + 1))).obj ⊗ I.sheaf ≅
      (L.tensorProduct (TauCeti.tensorPow hI.toInvertibleSheaf.dual n)).obj :=
  (tensorRight I.sheaf).mapIso (L.tensorProductObjIso _) ≪≫
    α_ L.obj (TauCeti.tensorPow hI.toInvertibleSheaf.dual (n + 1)).obj I.sheaf ≪≫
    (tensorLeft L.obj).mapIso (hI.tensorPowSuccIdealIso n) ≪≫
    (L.tensorProductObjIso _).symm

private def IsEffectiveCartier.tensorRightFullyFaithful (hI : I.IsEffectiveCartier) :
    (tensorRight I.sheaf).FullyFaithful := by
  rw [← hI.toInvertibleSheaf_obj, ← InvertibleSheaf.tensorRightDualEquivalence_inverse]
  exact hI.toInvertibleSheaf.tensorRightDualEquivalence.fullyFaithfulInverse

/-- A map `M(-D) ⟶ W`, or equivalently a section of its `W`-valued dual, twisted
by the inverse Cartier ideal to give a map `M ⟶ W(D)`. -/
def IsEffectiveCartier.dualSectionTwist (hI : I.IsEffectiveCartier)
    (M : X.Modules) (W : InvertibleSheaf X) :
    (M ⊗ I.sheaf ⟶ W.obj) ≃
      (M ⟶ (W.tensorProduct hI.toInvertibleSheaf.dual).obj) :=
  ((Iso.refl _).homCongr (hI.tensorDualCancelIso W).symm).trans
    hI.tensorRightFullyFaithful.homEquiv.symm

/-- Twisting the dual section and then evaluating against the Cartier ideal recovers its
original map. -/
@[reassoc (attr := simp)]
theorem IsEffectiveCartier.dualSectionTwist_whiskerRight (hI : I.IsEffectiveCartier)
    (M : X.Modules) (W : InvertibleSheaf X) (a : M ⊗ I.sheaf ⟶ W.obj) :
    hI.dualSectionTwist M W a ▷ I.sheaf ≫ (hI.tensorDualCancelIso W).hom = a := by
  apply (Iso.eq_comp_inv _).mp
  exact hI.tensorRightFullyFaithful.map_preimage
    (a ≫ (hI.tensorDualCancelIso W).inv)

variable (hI : I.IsEffectiveCartier)

/-- Twisting a section precomposed with the Cartier inclusion gives the original
section followed by the inclusion into the positively twisted target line bundle. -/
theorem IsEffectiveCartier.dualSectionTwist_comp_inclusion
    {M : X.Modules} (W : InvertibleSheaf X) (b : M ⟶ W.obj) :
    hI.dualSectionTwist M W (I.tensorSheafι M ≫ b) =
      b ≫ (hI.tensorDualCancelIso W).inv ≫
        I.tensorSheafι (W.tensorProduct hI.toInvertibleSheaf.dual).obj := by
  let N := W.tensorProduct hI.toInvertibleSheaf.dual
  let e := hI.tensorDualCancelIso W
  let t := hI.dualSectionTwist M W
  let c := b ≫ e.inv
  have hshift : I.tensorSheafι N.obj ▷ I.sheaf =
      I.tensorSheafι (N.obj ⊗ I.sheaf) :=
    (cancel_mono (I.tensorSheafι N.obj)).mp
      (I.tensorSheafι_naturality (I.tensorSheafι N.obj))
  have hcomp : (c ≫ I.tensorSheafι N.obj) ▷ I.sheaf ≫ e.hom =
      I.tensorSheafι M ≫ b := by
    rw [comp_whiskerRight, hshift, Category.assoc, tensorSheafι_naturality_assoc]
    simp [c]
  have he (a : M ⟶ N.obj) : t.symm a = a ▷ I.sheaf ≫ e.hom := by
    rw [← IsEffectiveCartier.dualSectionTwist_whiskerRight hI M W (t.symm a),
      Equiv.apply_symm_apply]
  exact t.symm.injective ((t.symm_apply_apply _).trans ((he _).trans hcomp).symm)

/-- Twisted dual sections vanishing on the divisor are exactly those obtained by
precomposing an ambient dual section with the Cartier inclusion. -/
theorem IsEffectiveCartier.pullback_dualSectionTwist_eq_zero_iff
    (M : X.Modules) (W : InvertibleSheaf X) (a : M ⊗ I.sheaf ⟶ W.obj) :
    (Scheme.Modules.pullback I.subschemeι).map (hI.dualSectionTwist M W a) = 0 ↔
      ∃ b : M ⟶ W.obj, a = I.tensorSheafι M ≫ b := by
  let N := W.tensorProduct hI.toInvertibleSheaf.dual
  let e := hI.tensorDualCancelIso W
  rw [I.pullback_map_eq_zero_iff_exists_comp_tensorSheafι N]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ≫ e.hom, (hI.dualSectionTwist M W).injective ?_⟩
    refine hc.trans ?_
    simp only [hI.dualSectionTwist_comp_inclusion, Category.assoc, e, Iso.hom_inv_id_assoc]
    rfl
  · rintro ⟨b, rfl⟩
    exact ⟨b ≫ e.inv, by rw [hI.dualSectionTwist_comp_inclusion, Category.assoc]⟩

include hI in
/-- Precomposition with the Cartier inclusion is injective on morphisms into a line bundle. -/
theorem IsEffectiveCartier.injective_precomp_inclusion
    (M : X.Modules) (W : InvertibleSheaf X) :
    Function.Injective (fun b : M ⟶ W.obj ↦ I.tensorSheafι M ≫ b) := by
  let N := W.tensorProduct hI.toInvertibleSheaf.dual
  let e := hI.tensorDualCancelIso W
  intro b c h
  have ht := congrArg (hI.dualSectionTwist M W) h
  simp only [hI.dualSectionTwist_comp_inclusion, ← Category.assoc] at ht
  exact (cancel_mono e.inv).mp ((cancel_mono (I.tensorSheafι N.obj)).mp ht)

end AlgebraicGeometry.Scheme.IdealSheafData
