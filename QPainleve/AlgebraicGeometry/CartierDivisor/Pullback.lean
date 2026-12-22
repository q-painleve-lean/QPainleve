/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.CartierDivisor.ZeroDivisor
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback

/-!
# Pullback of evaluation functionals of line bundle sections

When the zero ideal of a section is a pulled-back Cartier ideal, the dual line bundle is
that pulled-back ideal. Scalar comparisons of pulled-back sections are the same scalar
comparisons of their evaluations. The pullback of the zero ideal itself is Tau Ceti's
`InvertibleSheaf.zeroIdealSheaf_pullbackSections`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

noncomputable section

variable {X Y : Scheme.{u}}

/-- When a pulled-back Cartier ideal is the zero ideal of a nonzero section on an
integral scheme, the dual line bundle identifies with that pulled-back ideal.
The identification intertwines evaluation and the ideal inclusion. -/
theorem exists_iso_pullbackSheaf_of_zeroIdealSheaf [IsIntegral X]
    (L : InvertibleSheaf X) (f : X ⟶ Y) {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
    {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) (h : L.zeroIdealSheaf s = I.comap f) :
    ∃ e : (dual L).obj ≅ (Scheme.Modules.pullback f).obj I.sheaf,
      e.hom ≫ (Scheme.Modules.pullback f).map I.sheafι ≫ (pullbackObjUnitIso f).hom =
        L.sectionFunctional s := by
  let φ := L.sectionFunctional s
  have : Mono φ := L.mono_sectionFunctional hs
  have : IsIso (I.pullbackSheafHom f) :=
    I.isIso_pullbackSheafHom f hI (h ▸ L.isEffectiveCartier_zeroIdealSheaf hs)
  have hφ : φ.imageIdealSheaf = I.comap f := (L.imageIdealSheaf_sectionFunctional s).trans h
  have himage : φ.imageIdealSheaf = (I.comap f).sheafι.imageIdealSheaf :=
    hφ.trans (I.comap f).imageIdealSheaf_sheafι.symm
  obtain ⟨e, he⟩ := (φ.imageIdealSheaf_eq_iff_exists_iso_comp_eq (I.comap f).sheafι).mp himage
  refine ⟨e ≪≫ (asIso (I.pullbackSheafHom f)).symm, ?_⟩
  rw [← I.pullbackSheafHom_sheafι f]
  simpa only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc] using he

/-- A scalar comparison of pulled-back sections is the same scalar comparison of
their pulled-back evaluations on the dual. -/
theorem pullback_map_sectionFunctional_eq_smul (L : InvertibleSheaf Y)
    (f : X ⟶ Y) {s t : Γ(L.obj, ⊤)} (a : Γ(X, ⊤))
    (h : f.pullbackSections L.obj ⊤ s = a • f.pullbackSections L.obj ⊤ t) :
    (Scheme.Modules.pullback f).map (L.sectionFunctional s) ≫ (pullbackObjUnitIso f).hom =
      (Scheme.Modules.pullback f).map (L.sectionFunctional t) ≫ (pullbackObjUnitIso f).hom ≫
        globalSectionsSmul (𝟙_ X.Modules) a := by
  let P := Scheme.Modules.pullback f
  let K := (InvertibleSheaf.pullback f).obj L
  let e := eqToIso (dual_obj L)
  let e' := eqToIso (dual_obj K)
  let b := (P.ihomComparison L.obj).app (𝟙_ Y.Modules) ≫
    (ihom K.obj).map (pullbackObjUnitIso f).hom
  let c := (P.map e.hom ≫ b) ≫ e'.inv
  let pb (r : Γ(L.obj, ⊤)) : Γ(K.obj, ⊤) :=
    f.pullbackSectionsLE L.obj ⊤ ⊤ f.preimage_top.ge r
  have he (r : Γ(L.obj, ⊤)) :
      P.map (L.sectionFunctional r) ≫ (pullbackObjUnitIso f).hom =
        c ≫ K.sectionFunctional (pb r) := by
    have hr : K.obj.unitHomEquivTop.symm (pb r) =
        (pullbackObjUnitIso f).inv ≫ P.map (L.obj.unitHomEquivTop.symm r) :=
      (congrArg K.obj.unitHomEquivTop.symm (f.pullbackSectionsLE_top L.obj r)).trans
        (Scheme.Modules.unitHomEquivTop_symm_pullbackSections f _ r)
    let sy : 𝟙_ Y.Modules ⟶ L.obj := L.obj.unitHomEquivTop.symm r
    let sx : 𝟙_ X.Modules ⟶ K.obj := K.obj.unitHomEquivTop.symm (pb r)
    let vy := L.evaluationEquiv r
    let vx := K.evaluationEquiv (pb r)
    have hv : P.map vy ≫ (pullbackObjUnitIso f).hom = b ≫ vx := by
      have hy := (L.evaluationEquiv_apply r).trans
        (Scheme.Modules.dualHomUnitEquiv_symm_apply L.obj sy)
      let ev (t : 𝟙_ X.Modules ⟶ K.obj) :=
        (λ_ _).inv ≫ t ▷ (ihom K.obj).obj (𝟙_ X.Modules) ≫
          (ihom.ev K.obj).app (𝟙_ X.Modules)
      have hx : vx = ev sx := (K.evaluationEquiv_apply (pb r)).trans
        (Scheme.Modules.dualHomUnitEquiv_symm_apply K.obj sx)
      have hsx : sx = (pullbackObjUnitIso f).inv ≫ P.map sy := hr
      have hxe := hx.trans (congrArg ev hsx)
      refine (congrArg (fun t ↦ P.map t ≫ (pullbackObjUnitIso f).hom) hy).trans
        ((f.pullback_map_evaluation_comp_pullbackObjUnitIso_hom L.obj sy).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (b ≫ ·) hxe.symm)
    calc
      _ = P.map (e.hom ≫ vy) ≫ (pullbackObjUnitIso f).hom :=
        congrArg (fun v ↦ P.map v ≫ (pullbackObjUnitIso f).hom) (L.sectionFunctional_def r)
      _ = P.map e.hom ≫ P.map vy ≫ (pullbackObjUnitIso f).hom :=
        (congrArg (· ≫ (pullbackObjUnitIso f).hom) (P.map_comp e.hom vy)).trans
          (Category.assoc _ _ _)
      _ = P.map e.hom ≫ b ≫ vx := congrArg (P.map e.hom ≫ ·) hv
      _ = (P.map e.hom ≫ b) ≫ vx := (Category.assoc _ _ _).symm
      _ = (P.map e.hom ≫ b) ≫ e'.inv ≫ e'.hom ≫ vx :=
        congrArg ((P.map e.hom ≫ b) ≫ ·) (e'.inv_hom_id_assoc vx).symm
      _ = c ≫ (e'.hom ≫ vx) := (Category.assoc _ _ _).symm
      _ = _ := (congrArg (c ≫ ·) (K.sectionFunctional_def (pb r))).symm
  have ha : X.presheaf.map (f ⁻¹ᵁ (⊤ : Y.Opens)).leTop.op a = a :=
    (congrArg (fun g : Γ(X, ⊤) ⟶ Γ(X, ⊤) ↦ g a)
      (X.presheaf.map_id (Opposite.op ⊤))).trans (id_apply a)
  have h' : pb s = a • pb t := by
    simpa only [pb, Scheme.Hom.pullbackSectionsLE_top, ha] using!
      h.trans (K.obj.sectionsGlobal_smul (f ⁻¹ᵁ (⊤ : Y.Opens)) a (f.pullbackSections L.obj ⊤ t))
  have hscalar : K.sectionFunctional (pb s) =
      K.sectionFunctional (pb t) ≫ globalSectionsSmul (𝟙_ X.Modules) a := by
    rw [sectionFunctional_def, sectionFunctional_def, h', K.evaluationEquiv_smul, Category.assoc]
  exact (he s).trans ((congrArg (c ≫ ·) hscalar).trans
    ((reassoc_of% (he t)) _).symm)

end

end TauCeti.AlgebraicGeometry.InvertibleSheaf
