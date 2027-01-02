/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Basic
import QPainleve.AlgebraicGeometry.Modules.Subobject.Affine.Range
import QPainleve.AlgebraicGeometry.Modules.Subobject.Image

/-! # Induction on affine sections by pullback and generating families -/

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj TensorProduct

universe u

namespace CommRingCat.Hom

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

local notation "F" => pullback (Spec.map φ)

/-- For a quasi-coherent module over an affine base, the pulled-back
sections generate the sections over any affine test. -/
@[elab_as_elim]
theorem pullback_section_induction
    {M : (Spec R).Modules} [M.IsQuasicoherent]
    {motive : (𝟙_ (Spec S).Modules ⟶ (F).obj M) → Prop}
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsmul : ∀ (s : S) (c : 𝟙_ (Spec R).Modules ⟶ M),
      motive (globalSectionsSmul _ ((Scheme.ΓSpecIso S).inv s) ≫ ε F ≫ (F).map c))
    (b : 𝟙_ (Spec S).Modules ⟶ (F).obj M) : motive b := by
  let := φ.hom.toAlgebra
  let B := (F).obj M
  let e : (S ⊗[R] moduleSpecΓFunctor.obj M) ≃+ (𝟙_ (Spec S).Modules ⟶ B) :=
    (φ.moduleSpecΓPullbackIso M).toLinearEquiv.toAddEquiv.trans
      (B.moduleSpecΓAddEquiv.trans B.unitHomAddEquivTop.symm)
  obtain ⟨x, rfl⟩ := e.surjective b
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | tmul s m =>
    let c := M.unitHomEquivTop.symm (M.moduleSpecΓAddEquiv m)
    have hc : e (s ⊗ₜ[R] m) =
        globalSectionsSmul _ ((Scheme.ΓSpecIso S).inv s) ≫ ε F ≫ (F).map c := by
      apply B.unitHomEquivTop.injective
      change B.unitHomEquivTop ((B.moduleSpecΓAddEquiv.trans B.unitHomAddEquivTop.symm)
        ((φ.moduleSpecΓPullbackIso M).hom (s ⊗ₜ[R] m))) = _
      simp only [AddEquiv.trans_apply, unitHomAddEquivTop_symm_apply, Equiv.apply_symm_apply]
      erw [globalSectionsSmul_naturality,
        unitHomEquivTop_comp, globalSectionsSmul_app_top_apply,
        pullback_ε, Scheme.Hom.unitHomEquivTop_pullback _ c]
      have hs : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      erw [hs]
      erw [_root_.map_smul (φ.moduleSpecΓPullbackIso M).hom.hom,
        moduleSpecΓAddEquiv_smul, CommRingCat.Hom.moduleSpecΓPullbackIso_hom_one_tmul]
      rw [show M.unitHomEquivTop c = _ from M.unitHomEquivTop.apply_symm_apply _]
      erw [moduleSpecΓAddEquiv_apply, moduleSpecΓAddEquiv_apply]
    exact hc.symm ▸ hsmul s c

end CommRingCat.Hom

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {A : (Spec R).Modules} [A.IsQuasicoherent]
    {J : Type*} {L : J → (Spec R).Modules} [∀ j, (L j).IsQuasicoherent] (ι : ∀ j, L j ⟶ A)

/-- A family of quasi-coherent modules generating a quasi-coherent module
on an affine scheme also generates its sections additively. -/
@[elab_as_elim]
theorem section_induction_of_iSup_imageSubobject_eq_top
    (hι : ⨆ j, imageSubobject (ι j) = ⊤)
    {motive : (𝟙_ (Spec R).Modules ⟶ A) → Prop}
    (mem : ∀ j (a : 𝟙_ (Spec R).Modules ⟶ L j), motive (a ≫ ι j))
    (zero : motive 0) (add : ∀ a b, motive a → motive b → motive (a + b))
    (c : 𝟙_ (Spec R).Modules ⟶ A) : motive c := by
  let V := fun j ↦ LinearMap.range (moduleSpecΓFunctor.map (ι j)).hom
  have he : ⨆ j, V j = ⊤ := by
    have hq (j) : (imageSubobject (ι j) : (Spec R).Modules).IsQuasicoherent :=
      isQuasicoherent_imageSubobject (ι j)
    simpa only [range_moduleSpecΓFunctor_imageSubobject_arrow] using
      (iSup_sections_eq_top_iff hq).mpr hι
  let e (M : (Spec R).Modules) := M.moduleSpecΓAddEquiv.trans M.unitHomAddEquivTop.symm
  obtain ⟨x, rfl⟩ := (e A).surjective c
  have hx : x ∈ ⨆ j, V j := he.symm ▸ Submodule.mem_top
  refine Submodule.iSup_induction V (motive := fun z ↦ motive (e A z)) hx ?_ ?_ ?_
  · intro j x hx
    obtain ⟨y, rfl⟩ := hx
    have h : e A ((moduleSpecΓFunctor.map (ι j)).hom y) = e (L j) y ≫ ι j := by
      apply A.unitHomEquivTop.injective
      erw [unitHomEquivTop_comp]
      simp only [e, AddEquiv.trans_apply, unitHomAddEquivTop_symm_apply,
        Equiv.apply_symm_apply, Hom.moduleSpecΓAddEquiv_naturality]
    exact h.symm ▸ mem j (e (L j) y)
  · rwa [map_zero]
  · intro a b ha hb
    rw [map_add]
    exact add _ _ ha hb

end AlgebraicGeometry.Scheme.Modules
