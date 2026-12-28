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
  let e : CommSq r (r ≫ q) q (𝟙 Z) := ⟨(Category.comp_id _).symm⟩
  have he := pullbackComp_hom_app_comp_pullbackCompIsoOfCommSq_horiz_comp_hom_app e s A
  have hid (M : Z.Modules) : (pullbackCompIsoOfCommSq e).hom.app M =
      (pullbackComp r q).hom.app M ≫ (pullback (r ≫ q)).map ((pullbackId Z).inv.app M) := by
    erw [← cancel_mono ((pullback (r ≫ q)).map ((pullbackId Z).hom.app M)), Category.assoc,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.comp_id,
      ← pullbackComp_id_hom, pullbackCompIsoOfCommSq_hom_app]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, pullbackCongr, eqToIso.hom,
      eqToHom_app, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hh : (pullbackId Z).inv.app ((pullback h).obj A) ≫ (pullbackComp (𝟙 Z) h).hom.app A =
      eqToHom (by simp) := by
    rw [← cancel_mono ((pullbackComp (𝟙 Z) h).inv.app A ≫
      (pullbackId Z).hom.app ((pullback h).obj A)), Category.assoc, Iso.hom_inv_id_app_assoc,
      Iso.inv_hom_id_app, pseudofunctor_right_unitality_app, eqToHom_trans, eqToHom_refl]
  rw [hid, Category.assoc, ← (pullback (r ≫ q)).map_comp, hh] at he
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc,
    pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_map] at he ⊢
  exact he.symm

end AlgebraicGeometry.Scheme.Modules
