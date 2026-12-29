/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import QPainleve.Algebra.Category.ModuleCat.RestrictScalars

/-! # Pushing Ext classes along a linear family of maps over a base ring -/

public noncomputable section

open CategoryTheory ModuleCat

universe u v w

namespace CategoryTheory.Abelian.Ext

variable {k : Type v} {R : Type u} [CommRing k] [CommRing R] (f : k →+* R)
    (M X Y : ModuleCat.{u} R) (n : ℕ) {U : Type w} [AddCommGroup U] [Module k U]
    (g : U →ₗ[k] (restrictScalars f).obj (of R (X →ₗ[R] Y)))

/-- Push an extension class along each member of a family, linearly in
both the class and the parameter. -/
def postcompFamily :
    (restrictScalars f).obj (of R (Ext.{u} M X n)) →ₗ[k]
      U →ₗ[k] (restrictScalars f).obj (of R (Ext.{u} M Y n)) :=
  let e : (X →ₗ[R] Y) ≃ₗ[R] Ext.{u} X Y 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  let b := Ext.bilinearCompOfLinear R M X Y n 0 n (add_zero n)
  LinearMap.lcomp k _ g ∘ₗ restrictScalarsBilinear f (b.compl₂ e.toLinearMap)

@[simp] theorem postcompFamily_apply (η : Ext.{u} M X n) (s : U) :
    postcompFamily f M X Y n g η s =
      η.comp (Ext.mk₀ (ofHom (X := X) (Y := Y) (g s))) (add_zero n) := by
  unfold postcompFamily
  dsimp only [LinearMap.comp_apply, LinearMap.lcomp_apply]
  erw [restrictScalarsBilinear_apply]
  change η.comp ((Ext.linearEquiv₀.symm : (X ⟶ Y) ≃ₗ[R] Ext.{u} X Y 0)
    (ofHom (X := X) (Y := Y) (g s))) (add_zero n) = _
  rw [Ext.linearEquiv₀_symm_apply]

end CategoryTheory.Abelian.Ext
