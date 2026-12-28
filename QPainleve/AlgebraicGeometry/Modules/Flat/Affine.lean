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

/-- Flatness on a single affine chart can be read on all stalks in that
chart. This is the chartwise criterion inside Tau Ceti's
`isFlatOver_iff_flat_sections`, whose statement quantifies over all charts. -/
theorem flat_sections_iff_flat_stalks_on_affine [M.IsQuasicoherent] (π : X ⟶ S)
    (W : S.affineOpens) (V : X.affineOpens) (e : V.val ≤ π ⁻¹ᵁ W.val) :
    letI : Module Γ(S, W.val) Γ(M, V.val) := Module.compHom _ (π.appLE W V e).hom
    Module.Flat Γ(S, W.val) Γ(M, V.val) ↔ ∀ x : V.val,
      letI : Module (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
        Module.compHom _ (π.stalkMap x).hom
      Module.Flat (S.presheaf.stalk (π x)) (M.presheaf.stalk x) := by
  let : Algebra Γ(S, W.val) Γ(X, V.val) := (π.appLE W V e).hom.toAlgebra
  let : Module Γ(S, W.val) Γ(M, V.val) := Module.compHom _ (π.appLE W V e).hom
  have : IsScalarTower Γ(S, W.val) Γ(X, V.val) Γ(M, V.val) := .of_compHom ..
  let (x : V.val) : Module Γ(S, W.val) (M.presheaf.stalk x) :=
    Module.compHom _ (algebraMap Γ(S, W.val) Γ(X, V.val))
  have (x : V.val) : IsScalarTower Γ(S, W.val) Γ(X, V.val) (M.presheaf.stalk x) :=
    .of_compHom ..
  rw [M.flat_sections_iff_of_isScalarTower V.property Γ(S, W.val)]
  refine forall_congr' fun x ↦ ?_
  let y : W.val := ⟨π x, e x.property⟩
  let : Algebra Γ(S, W.val) (S.presheaf.stalk (y : S)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf y
  let : Module (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
    Module.compHom _ (π.stalkMap x).hom
  have : IsScalarTower Γ(S, W.val) (S.presheaf.stalk (π x)) (M.presheaf.stalk x) :=
    .of_algebraMap_smul fun r m ↦
      congrArg (· • m) congr($(π.appLE_germ W.val V.val e x.property) r).symm
  have := W.property.isLocalization_stalk y
  exact (Module.flat_iff_of_isLocalization (S.presheaf.stalk (y : S))
    (W.property.primeIdealOf y).asIdeal.primeCompl _).symm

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
  apply (flat_sections_iff_flat_stalks_on_affine (M := M) (f ≫ π)
    ⟨W, hW⟩ ⟨V, hU.preimage f⟩ hv).mp _ ⟨x, hxU⟩
  have H := isFlatOver_iff_flat_sections.mp h ⟨W, hW⟩ ⟨U, hU⟩ hUW
  have ha : (f ≫ π).appLE W V hv = π.appLE W U hUW ≫ f.app U := by
    rw [f.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  change @Module.Flat Γ(S, W) Γ(M, V) _ _
    (Module.compHom _ ((f ≫ π).appLE W V hv).hom)
  rw [ha]
  exact H

/-- Relative flatness is preserved and reflected by affine direct image. -/
theorem isFlatOver_pushforward_iff [IsAffineHom f] [M.IsQuasicoherent] :
    ((pushforward f).obj M).IsFlatOver π ↔ M.IsFlatOver (f ≫ π) :=
  ⟨.of_affine_pushforward, .pushforward⟩

end AlgebraicGeometry.Scheme.Modules
