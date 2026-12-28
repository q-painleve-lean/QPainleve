/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-! # Relative flatness is detected by affine direct image -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S : Scheme.{u}} {f : X ⟶ Y} {π : Y ⟶ S} {M : X.Modules}

/-- Direct image along an affine morphism reflects flatness over an
arbitrary base. On a base affine, test at a point using the inverse image
of an affine neighbourhood of its image and then localize. -/
theorem IsFlatOver.of_affine_pushforward [IsAffineHom f] [M.IsQuasicoherent]
    (h : ((Scheme.Modules.pushforward f).obj M).IsFlatOver π) : M.IsFlatOver (f ≫ π) := by
  rw [isFlatOver_iff]
  intro x
  obtain ⟨W, hW, hxW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (π (f x)))
  obtain ⟨U, hU, hxU, hsub⟩ := exists_isAffineOpen_mem_and_subset (U := π ⁻¹ᵁ W) hxW
  have hUW : U ≤ π ⁻¹ᵁ W := hsub
  let V := f ⁻¹ᵁ U
  have hv : V ≤ (f ≫ π) ⁻¹ᵁ W := f.preimage_mono hUW
  let a := (f ≫ π).appLE W V hv
  let : Algebra Γ(S, W) Γ(X, V) := a.hom.toAlgebra
  let : Module Γ(S, W) Γ(M, V) := Module.compHom _ a.hom
  have : IsScalarTower Γ(S, W) Γ(X, V) Γ(M, V) := .of_compHom ..
  let (z : V) : Module Γ(S, W) (M.presheaf.stalk z) := Module.compHom _ a.hom
  have (z : V) : IsScalarTower Γ(S, W) Γ(X, V) (M.presheaf.stalk z) := .of_compHom ..
  have hV : Module.Flat Γ(S, W) Γ(M, V) := by
    have H := isFlatOver_iff_flat_sections.mp h ⟨W, hW⟩ ⟨U, hU⟩ hUW
    have ha : a = π.appLE W U hUW ≫ f.app U := by
      rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    change @Module.Flat Γ(S, W) Γ(M, V) _ _ (Module.compHom _ a.hom)
    rw [ha]
    exact H
  have hx := (M.flat_sections_iff_of_isScalarTower (hU.preimage f) Γ(S, W)).mp hV ⟨x, hxU⟩
  let z : V := ⟨x, hxU⟩
  let y : W := ⟨(f ≫ π) x, hxW⟩
  let : Algebra Γ(S, W) (S.presheaf.stalk (y : S)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf y
  let : Module (S.presheaf.stalk (y : S)) (M.presheaf.stalk z) :=
    Module.compHom _ ((f ≫ π).stalkMap x).hom
  have : IsScalarTower Γ(S, W) (S.presheaf.stalk (y : S)) (M.presheaf.stalk z) :=
    .of_algebraMap_smul fun r m ↦
      congrArg (· • m) congr($((f ≫ π).appLE_germ W V hv z.property) r).symm
  have := hW.isLocalization_stalk y
  exact (Module.flat_iff_of_isLocalization (S.presheaf.stalk (y : S))
    (hW.primeIdealOf y).asIdeal.primeCompl (M.presheaf.stalk z)).mpr hx

/-- Relative flatness is preserved and reflected by affine direct image. -/
theorem isFlatOver_pushforward_iff [IsAffineHom f] [M.IsQuasicoherent] :
    ((pushforward f).obj M).IsFlatOver π ↔ M.IsFlatOver (f ≫ π) :=
  ⟨.of_affine_pushforward, .pushforward⟩

end AlgebraicGeometry.Scheme.Modules
