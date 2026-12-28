/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Pullback comparisons on commutative squares -/

public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

/-- Naturality of the canonical comparison along an arrow into an overlap. -/
@[reassoc] theorem pullbackCompIsoOfCommSq_pullback {Y R X Z : Scheme.{u}}
    {p : R ⟶ X} {q : R ⟶ Z} {g : X ⟶ Y} {h : Z ⟶ Y} (s : CommSq p q g h)
    {S : Scheme.{u}} (r : S ⟶ R)
    (t : CommSq (r ≫ p) (r ≫ q) g h) (A : Y.Modules) :
    (pullback r).map ((pullbackCompIsoOfCommSq s).hom.app A) ≫
      (pullbackComp r q).hom.app ((pullback h).obj A) =
      (pullbackComp r p).hom.app ((pullback g).obj A) ≫
        (pullbackCompIsoOfCommSq t).hom.app A := by
  have he := pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
    r q h rfl A
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id] at he
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [← he, pullback_map_pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp [pullbackCongr]

end AlgebraicGeometry.Scheme.Modules
