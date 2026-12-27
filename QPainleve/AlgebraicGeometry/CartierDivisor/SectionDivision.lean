/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Division
public import QPainleve.AlgebraicGeometry.CartierDivisor.ZeroDivisor
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.Product

/-!
# Dividing sections by an effective Cartier divisor

Tau Ceti divides a section of a line bundle that vanishes along an effective Cartier divisor
by that divisor. The zero ideal of a section is the product of the zero ideal of its quotient
with the divisor's ideal. The zero ideal of a nonzero section is characterized by the frame of
the twisted bundle obtained by dividing by it. This is the section form of the effective Cartier
divisor correspondence in the Stacks Project,
[Lemma 31.15.10](https://stacks.math.columbia.edu/tag/01X0).
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I : X.IdealSheafData}

private theorem exists_iso_tensorLift_iff (φ : (ihom L.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules)
    [Mono φ] :
    (∃ e : 𝟙_ X.Modules ≅ I.sheaf ⊗ L.obj,
      e.hom ≫ I.sheafι ▷ L.obj ≫ (λ_ L.obj).hom = dualHomUnitEquiv L.obj φ) ↔
        φ.imageIdealSheaf = I := by
  let M := L.obj
  let i : I.sheaf ⟶ 𝟙_ X.Modules := I.sheafι
  let E := dualHomTensorEquiv M I.sheaf
  have heval (ψ : (ihom M).obj (𝟙_ X.Modules) ⟶ I.sheaf) :
      dualHomUnitEquiv M (ψ ≫ i) = E ψ ≫ i ▷ M ≫ (λ_ M).hom := by
    rw [← dualHomTensorEquiv_comp_leftUnitor, dualHomTensorEquiv_comp, Category.assoc]
  constructor
  · rintro ⟨e, he⟩
    let ψ := E.symm e.hom
    have hψ : E ψ = e.hom := E.apply_symm_apply _
    have : IsIso (E ψ) := hψ ▸ inferInstance
    have hIso : IsIso ψ := (isIso_dualHomTensorEquiv_iff L ψ).mp ‹_›
    have hφ : ψ ≫ i = φ := (dualHomUnitEquiv M).injective (by rw [heval, hψ]; exact he)
    have hImg : (ψ ≫ i).imageIdealSheaf = i.imageIdealSheaf :=
      i.imageIdealSheaf_comp_iso (asIso ψ)
    rw [← hφ, hImg]
    exact I.imageIdealSheaf_sheafι
  · intro h
    subst I
    let ψ := φ.toImageIdealSheaf
    have hIso : IsIso (dualHomTensorEquiv M φ.imageIdealSheaf.sheaf ψ) :=
      (isIso_dualHomTensorEquiv_iff L ψ).mpr inferInstance
    exact ⟨asIso _, (heval ψ).symm.trans
      (congrArg (dualHomUnitEquiv M) φ.toImageIdealSheaf_ι)⟩

/-- The zero ideal of a nonzero section is the ideal for which division yields a frame
of the twisted line bundle. -/
theorem zeroIdealSheaf_eq_iff_exists_iso_tensorLift [IsIntegral X]
    {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    L.zeroIdealSheaf s = I ↔
      ∃ e : 𝟙_ X.Modules ≅ I.sheaf ⊗ L.obj,
        e.hom ≫ I.sheafι ▷ L.obj ≫ (λ_ L.obj).hom = L.obj.unitHomEquivTop.symm s := by
  let φ := L.evaluationEquiv s
  have : Mono φ := L.mono_evaluationEquiv hs
  have heval : dualHomUnitEquiv L.obj φ = L.obj.unitHomEquivTop.symm s :=
    (congrArg _ (L.evaluationEquiv_apply s)).trans ((dualHomUnitEquiv L.obj).apply_symm_apply _)
  rw [L.zeroIdealSheaf_def, ← heval]
  exact (exists_iso_tensorLift_iff L φ).symm

/-- The zero ideal of a section mapped through the Cartier twist inclusion is the
product of its original zero ideal with the divisor ideal. -/
theorem zeroIdealSheaf_idealTwistInclusion [IsIntegral X] (hI : I.IsEffectiveCartier)
    (t : Γ((hI.toInvertibleSheaf.tensorProduct L).obj, ⊤)) :
    L.zeroIdealSheaf ((L.idealTwistInclusion hI).app ⊤ t) =
      ((hI.toInvertibleSheaf.tensorProduct L).zeroIdealSheaf t) * I := by
  let H := hI.toInvertibleSheaf.tensorProduct L
  let s := (L.idealTwistInclusion hI).app ⊤ t
  by_cases hs : s = 0
  · have ht : t = 0 :=
      (L.idealTwistInclusion hI).app_injective_of_mono ⊤ (hs.trans (map_zero _).symm)
    have ht' : L.zeroIdealSheaf s = ⊥ := hs ▸ L.zeroIdealSheaf_zero
    calc
      _ = ⊥ := ht'
      _ = _ := by
        rw [ht, zeroIdealSheaf_zero]
        ext U a
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
          Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.bot_mul]
  have ht : t ≠ 0 := fun h ↦ hs
    ((congrArg ((L.idealTwistInclusion hI).app ⊤) h).trans (map_zero _))
  let J := H.zeroIdealSheaf t
  obtain ⟨e, he⟩ := (H.zeroIdealSheaf_eq_iff_exists_iso_tensorLift (I := J) ht).mp rfl
  let i := L.idealTwistIso hI
  have := J.isIso_sheafMul hI
  let d := e ≪≫ whiskerLeftIso J.sheaf i ≪≫ (α_ J.sheaf I.sheaf L.obj).symm ≪≫
    whiskerRightIso (asIso (J.sheafMul I)) L.obj
  refine (L.zeroIdealSheaf_eq_iff_exists_iso_tensorLift (I := J * I) hs).mpr ⟨d, ?_⟩
  have hs' : (H.obj.unitHomEquivTop.symm t : 𝟙_ X.Modules ⟶ H.obj) ≫
      L.idealTwistInclusion hI = L.obj.unitHomEquivTop.symm s := by
    apply L.obj.unitHomEquivTop.injective
    rw [unitHomEquivTop_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [← hs', ← he]
  simp only [d, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    asIso_hom, Category.assoc]
  erw [J.sheafMul_whiskerRight_comp_sheafι I L.obj]
  simp only [idealTwistInclusion_def, Scheme.IdealSheafData.sheafιUnit_def, i]
  -- The ideal inclusions have target the structure sheaf, presented here as the tensor unit.
  erw [whisker_exchange_assoc, leftUnitor_naturality_assoc]
  let j : J.sheaf ⟶ 𝟙_ X.Modules := J.sheafι
  exact ((Category.assoc e.hom (j ▷ H.obj ≫ (λ_ H.obj).hom) _).trans
    (congrArg (e.hom ≫ ·) (Category.assoc (j ▷ H.obj) (λ_ H.obj).hom _))).symm

end TauCeti.AlgebraicGeometry.InvertibleSheaf
