/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Inclusion
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection

/-!
# Twisting modules by a Cartier divisor

Canceling the invertible Cartier ideal against its dual identifies
maps `M(-D) ⟶ W` with maps `M ⟶ W(D)`. The cancellation uses the evaluation
of the ideal sheaf against its dual. For arbitrary modules the positive
twist map is induced by the canonical section. When tensoring preserves
finite limits this map starts the Cartier short exact sequence.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Limits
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
  let a := hI.dualTensorIdealIso
  (tensorRightEquivalenceOfIso (β_ _ _ ≪≫ a) a).counitIso.app M

/-- The forward map reassociates and evaluates the dual on the Cartier ideal. -/
theorem IsEffectiveCartier.positiveTwistIdealIso_hom (hI : I.IsEffectiveCartier)
    (M : X.Modules) :
    (hI.positiveTwistIdealIso M).hom =
      (α_ M _ _).hom ≫ M ◁ hI.dualTensorIdealIso.hom ≫ (ρ_ M).hom :=
  tensorRightEquivalenceOfIso_counitIso_hom_app
    (β_ _ _ ≪≫ hI.dualTensorIdealIso) hI.dualTensorIdealIso M

/-- The inverse map inserts the dual and the Cartier ideal by inverse evaluation. -/
theorem IsEffectiveCartier.positiveTwistIdealIso_inv (hI : I.IsEffectiveCartier)
    (M : X.Modules) :
    (hI.positiveTwistIdealIso M).inv =
      (ρ_ M).inv ≫ M ◁ hI.dualTensorIdealIso.inv ≫ (α_ M _ _).inv :=
  tensorRightEquivalenceOfIso_counitIso_inv_app
    (β_ _ _ ≪≫ hI.dualTensorIdealIso) hI.dualTensorIdealIso M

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

/-- Cancelling the positive twist commutes with every module morphism. -/
@[reassoc]
theorem IsEffectiveCartier.positiveTwistIdealIso_naturality (hI : I.IsEffectiveCartier)
    {M N : X.Modules} (f : M ⟶ N) :
    f ▷ hI.toInvertibleSheaf.dual.obj ▷ I.sheaf ≫ (hI.positiveTwistIdealIso N).hom =
      (hI.positiveTwistIdealIso M).hom ≫ f := by
  let a := hI.dualTensorIdealIso
  exact (tensorRightEquivalenceOfIso (β_ _ _ ≪≫ a) a).counitIso.hom.naturality f

open CategoryTheory.MonoidalClosed

local notation "dualIdeal " J:arg =>
  Functor.obj (ihom (C := Scheme.Modules X) (sheaf J)) (𝟙_ (Scheme.Modules X))

/-- Evaluation of the canonical section on the ideal is its inclusion. -/
theorem tensorWithSection_dualSheafSection_comp_evaluation (I : X.IdealSheafData) :
    Modules.tensorWithSection (L := dualIdeal I) I.sheaf I.dualSheafSection ≫
      (ihom.ev (C := X.Modules) I.sheaf).app (𝟙_ X.Modules) = I.sheafι := by
  ext U m
  erw [Modules.Hom.comp_app, ConcreteCategory.comp_apply, Modules.tensorWithSection_app_apply,
    Modules.tmulRight_apply]
  refine (SheafOfModules.ihom_ev_app_tmul (R := X.sheaf) I.sheaf (𝟙_ _) U m
    ((dualIdeal I).presheaf.map U.leTop.op I.dualSheafSection)).trans ?_
  refine (I.sheaf.ihomObjEquiv_map_app (SheafOfModules.unit X.ringCatSheaf)
    I.dualSheafSection U.leTop (𝟙 U) m).trans ?_
  rw [I.ihomObjEquiv_dualSheafSection]
  rfl

/-- The positive Cartier twist is the dual of the ideal sheaf. -/
theorem IsEffectiveCartier.dual_toInvertibleSheaf_obj (hI : I.IsEffectiveCartier) :
    hI.toInvertibleSheaf.dual.obj = dualIdeal I := by
  rw [InvertibleSheaf.dual_obj, hI.toInvertibleSheaf_obj]
  rfl

/-- The map to the positive twist is tensoring with the canonical Cartier section.
It need not be injective for an arbitrary module. -/
def IsEffectiveCartier.toPositiveTwist (hI : I.IsEffectiveCartier) (M : X.Modules) :
    M ⟶ M ⊗ hI.toInvertibleSheaf.dual.obj :=
  M.tensorWithSection ((eqToHom hI.dual_toInvertibleSheaf_obj.symm).app ⊤ I.dualSheafSection)

theorem IsEffectiveCartier.toPositiveTwist_eq_tensorWithSection
    (hI : I.IsEffectiveCartier) (M : X.Modules) :
    hI.toPositiveTwist M = M.tensorWithSection
      ((eqToHom hI.dual_toInvertibleSheaf_obj.symm).app ⊤ I.dualSheafSection) := by rfl

@[reassoc] theorem IsEffectiveCartier.toPositiveTwist_naturality
    (hI : I.IsEffectiveCartier) {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ hI.toPositiveTwist N = hI.toPositiveTwist M ≫ φ ▷ hI.toInvertibleSheaf.dual.obj := by
  rw [toPositiveTwist_eq_tensorWithSection, toPositiveTwist_eq_tensorWithSection,
    Modules.tensorWithSection_comp_whiskerRight]

private theorem evaluation_dual_transport (L : InvertibleSheaf X) (J : X.Modules)
    (e : L.obj = J) (d : L.dual.obj = (ihom J).obj (𝟙_ X.Modules)) :
    L.dual.obj ◁ eqToHom e.symm ≫ (β_ _ _).hom ≫ L.evaluationDualIso.hom =
      eqToHom d ▷ J ≫ (β_ _ _).hom ≫ (ihom.ev J).app (𝟙_ X.Modules) := by
  subst J
  rw [InvertibleSheaf.evaluationDualIso_hom, InvertibleSheaf.evaluationDualIsoSheaf_hom,
    eqToIso.hom, eqToHom_refl, whiskerLeft_id, Category.id_comp,
    BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_eqToHom]
  rfl

private theorem IsEffectiveCartier.section_whiskerRight (hI : I.IsEffectiveCartier) :
    let s := (dualIdeal I).unitHomEquivTop.symm I.dualSheafSection
    (s ≫ eqToHom hI.dual_toInvertibleSheaf_obj.symm) ▷ I.sheaf ≫
      hI.dualTensorIdealIso.hom = I.tensorSheafι (𝟙_ X.Modules) := by
  dsimp only
  have he := I.tensorWithSection_dualSheafSection_comp_evaluation
  erw [Modules.tensorWithSection_def, Category.assoc] at he
  rw [dualTensorIdealIso_hom, evaluation_dual_transport _ _ hI.toInvertibleSheaf_obj
    hI.dual_toInvertibleSheaf_obj]
  erw [← comp_whiskerRight_assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, BraidedCategory.braiding_naturality_left_assoc,
    braiding_tensorUnit_left_assoc, he, tensorSheafι_eq_whiskerLeft_sheafιUnit,
    ← unitors_equal, leftUnitor_naturality, sheafιUnit_def]
  rfl

/-- After evaluation, the canonical section is the tensor of the ideal
inclusion with its dual. -/
theorem IsEffectiveCartier.toPositiveTwist_eq_whiskerLeft_tensorSheafι
    (hI : I.IsEffectiveCartier) (M : X.Modules) :
    hI.toPositiveTwist M =
      (ρ_ M).inv ≫ M ◁
        (hI.dualTensorIdealIso.inv ≫ I.tensorSheafι hI.toInvertibleSheaf.dual.obj) := by
  erw [toPositiveTwist_eq_tensorWithSection, ← Modules.tensorWithSection_comp_whiskerLeft,
    Modules.tensorWithSection_def, Category.assoc, ← whiskerLeft_comp]
  refine congrArg (fun s ↦ (ρ_ M).inv ≫ M ◁ s) ?_
  let L := hI.toInvertibleSheaf.dual.obj
  apply hI.tensorRightFullyFaithful.map_injective
  apply (cancel_mono hI.dualTensorIdealIso.hom).mp
  erw [hI.section_whiskerRight]
  change _ = (hI.dualTensorIdealIso.inv ≫ I.tensorSheafι L) ▷ I.sheaf ≫ _
  rw [comp_whiskerRight,
    tensorSheafι_whiskerRight L, Category.assoc, tensorSheafι_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem IsEffectiveCartier.positiveTwistIdealIso_hom_comp_toPositiveTwist
    (hI : I.IsEffectiveCartier) (M : X.Modules) :
    (hI.positiveTwistIdealIso M).hom ≫ hI.toPositiveTwist M =
      I.tensorSheafι (M ⊗ hI.toInvertibleSheaf.dual.obj) := by
  rw [toPositiveTwist_eq_whiskerLeft_tensorSheafι, positiveTwistIdealIso_hom]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id_assoc, tensorSheafι_eq_whiskerLeft_sheafιUnit,
    tensorSheafι_eq_whiskerLeft_sheafιUnit, rightUnitor_tensor_hom,
    whiskerLeft_comp, ← associator_naturality_right_assoc]

/-- The canonical map vanishes after restriction to the divisor. -/
@[reassoc]
theorem IsEffectiveCartier.toPositiveTwist_comp_restriction
    (hI : I.IsEffectiveCartier) (M : X.Modules) :
    let N := M ⊗ hI.toInvertibleSheaf.dual.obj
    hI.toPositiveTwist M ≫ (ρ_ N).inv ≫ N ◁ I.toPushforwardSubscheme = 0 := by
  dsimp only
  apply (cancel_epi (hI.positiveTwistIdealIso M).hom).mp
  rw [positiveTwistIdealIso_hom_comp_toPositiveTwist_assoc, tensorSheafι_def,
    Category.assoc, Iso.hom_inv_id_assoc, comp_zero]
  exact ((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map
    (tensorLeft (M ⊗ hI.toInvertibleSheaf.dual.obj))).zero

/-- The positive Cartier sequence for a module whose tensor functor
preserves finite limits, in particular for a finite locally free sheaf. -/
theorem IsEffectiveCartier.shortExact_toPositiveTwist
    (hI : I.IsEffectiveCartier) (M : X.Modules) [PreservesFiniteLimits (tensorLeft M)] :
    let N := M ⊗ hI.toInvertibleSheaf.dual.obj
    (ShortComplex.mk (hI.toPositiveTwist M) ((ρ_ N).inv ≫ N ◁ I.toPushforwardSubscheme)
      (hI.toPositiveTwist_comp_restriction M)).ShortExact := by
  let L := hI.toInvertibleSheaf.dual.obj
  let N := M ⊗ L
  have : PreservesLimits (tensorLeft L) :=
    SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree hI.toInvertibleSheaf.dual.obj
  have : PreservesFiniteLimits (tensorLeft N) :=
    preservesFiniteLimits_of_natIso (tensorLeftTensor M L).symm
  refine ShortComplex.shortExact_of_iso ?_
    (I.shortExact_toPushforwardSubscheme.map_of_exact (tensorLeft N))
  refine ShortComplex.isoMk (hI.positiveTwistIdealIso M) (ρ_ N) (Iso.refl _) ?_ ?_
  · exact (hI.positiveTwistIdealIso_hom_comp_toPositiveTwist M).trans (I.tensorSheafι_def N)
  · exact (Iso.hom_inv_id_assoc (ρ_ N) _).trans (Category.comp_id _).symm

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
  have hcomp : (c ≫ I.tensorSheafι N.obj) ▷ I.sheaf ≫ e.hom =
      I.tensorSheafι M ≫ b := by
    rw [comp_whiskerRight, tensorSheafι_whiskerRight N.obj, Category.assoc,
      tensorSheafι_naturality_assoc]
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
