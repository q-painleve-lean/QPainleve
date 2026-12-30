/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-! # The adjunction comparison with global functions -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- The mate of the identification of the free rank-one sheaf with the structure
sheaf is invertible exactly when every global function is a unique scalar. -/
theorem isIso_pullbackTildeAdjunction_homEquiv_self_iff :
    IsIso ((pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom) ↔
      Function.Bijective (baseRingToGlobalSections R X) := by
  let M := 𝟙_ X.Modules
  let e := (Linear.homCongr R (pullbackTildeSelfIso R X).symm (Iso.refl M)).trans
    (((pullbackTildeAdjunction R X).homLinearEquiv R (ModuleCat.of R R) M).trans
      (ModuleCat.homSelfLinearEquiv R _))
  let g := (pullbackTildeAdjunction R X).homEquiv _ _ (pullbackTildeSelfIso R X).hom
  have he : e (𝟙 M) = g.hom 1 := by
    simp only [e, LinearEquiv.trans_apply, Linear.homCongr_apply, Category.comp_id,
      Iso.refl_hom, Iso.symm_inv, Adjunction.homLinearEquiv_apply,
      ModuleCat.homSelfLinearEquiv_apply]
    rfl
  have hg : ⇑g.hom = e ∘ (fun f : End M ↦ f.asHom) ∘
      globalSectionsAction M ∘ baseRingToGlobalSections R X := by
    funext r
    change g.hom r = e ((globalSectionsAction M (baseRingToGlobalSections R X r)).asHom)
    rw [globalSectionsAction_apply, ← Category.id_comp (globalSectionsSmul _ _),
      ← smul_eq_comp_globalSectionsSmul]
    change g.hom r = e (r • 𝟙 M)
    rw [_root_.map_smul, he, ← _root_.map_smul]
    simp
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective g.hom ↔ _
  rw [hg, Function.Bijective.of_comp_iff' e.bijective]
  have hb : Function.Bijective (fun f : End M ↦ f.asHom) :=
    Function.bijective_iff_has_inverse.mpr ⟨End.of, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Function.Bijective.of_comp_iff' hb, Function.Bijective.of_comp_iff'
    (globalSectionsAction_bijective M)]

end AlgebraicGeometry.Scheme.Modules
