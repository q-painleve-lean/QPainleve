/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic

/-! # The unit of the quotient by an ideal sheaf -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {X : Scheme.{u}} {I : X.IdealSheafData}

/-- For an embedded structure sheaf of a closed subscheme, the image of the unit
section has exactly the defining ideal as its annihilator on every open. -/
@[simp] theorem torsionOf_unit_eq_sections {M : X.Modules} (f : I.pushforwardSubscheme ⟶ M)
    [Mono f] (U : X.Opens) :
    Ideal.torsionOf Γ(X, U) Γ(M, U)
      (f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U)))) = I.sections U := by
  ext r
  have he : r • f.app U (I.toPushforwardSubscheme.app U (1 : Γ(X, U))) =
      f.app U (I.toPushforwardSubscheme.app U r) := by
    erw [← Modules.Hom.app_smul, ← Modules.Hom.app_smul]
    exact congrArg (fun s : Γ(X, U) ↦ f.app U (I.toPushforwardSubscheme.app U s)) (mul_one r)
  rw [Ideal.mem_torsionOf_iff, he, ← map_zero (f.app U).hom, (f.app_injective_of_mono U).eq_iff]
  exact I.subschemeι_app_eq_zero_iff

/-- A functional followed by the quotient by its image vanishes. -/
@[reassoc (attr := simp)]
theorem comp_toPushforwardSubscheme_imageIdealSheaf
    {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ Modules.unit X) :
    φ ≫ φ.imageIdealSheaf.toPushforwardSubscheme = 0 := by
  refine ((reassoc_of% φ.toImageIdealSheaf_ι)
    φ.imageIdealSheaf.toPushforwardSubscheme).symm.trans ?_
  erw [Category.assoc, IdealSheafData.sheafι_toPushforwardSubscheme, Limits.comp_zero]

/-- The quotient by a subsheaf of the structure sheaf, presented by any
embedding of a quasi-coherent module. -/
theorem shortExact_toPushforwardSubscheme_imageIdealSheaf
    {M : X.Modules} [M.IsQuasicoherent] (φ : M ⟶ Modules.unit X) [Mono φ] :
    (ShortComplex.mk φ φ.imageIdealSheaf.toPushforwardSubscheme
      φ.comp_toPushforwardSubscheme_imageIdealSheaf).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_ φ.imageIdealSheaf.shortExact_toPushforwardSubscheme
  refine ShortComplex.isoMk φ.imageIdealSheafIso.symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · symm
    change φ.imageIdealSheaf.sheafι ≫ 𝟙 _ = φ.imageIdealSheafIso.inv ≫ φ
    erw [Category.comp_id, Iso.eq_inv_comp]
    exact φ.imageIdealSheafIso_hom_ι
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

end AlgebraicGeometry.Scheme.Modules.Hom
