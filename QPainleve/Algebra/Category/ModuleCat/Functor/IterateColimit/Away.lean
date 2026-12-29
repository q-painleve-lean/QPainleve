/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LocalizedModule.Away.Iterate
public import QPainleve.Algebra.Category.ModuleCat.Functor.IterateColimit.Exact

/-! # Localizing a module-valued functor via pointwise parameter actions -/

public section

open CategoryTheory

universe u

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Ring R]
    {F G : C ⥤ ModuleCat.{u} R} (τ : F ⟶ F) (σ : G ⟶ G)
    (f : F ⟶ G) (hf : f ≫ σ = τ ≫ f) (X : C)
    {A : Type*} [CommSemiring A] [Module A (F.obj X)] [Module A (G.obj X)]
    (s : A) (g : F.obj X →ₗ[A] G.obj X)
    (hτ : ∀ x, (τ.app X).hom x = s • x) (hσ : ∀ y, (σ.app X).hom y = s • y)
    (he : ∀ x, (f.app X).hom x = g x)

include hτ hσ he in
/-- Invertibility of the target parameter and of the colimit comparison
together identify ordinary module localization, even when the extra
module structures are supplied only at the given object. -/
theorem isLocalizedModule_away_iff_isIso_and_isIso_mapIterateColimit_app :
    IsLocalizedModule.Away s g ↔ IsIso (σ.app X) ∧ IsIso ((τ.mapIterateColimit σ f hf).app X) := by
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective,
    mapIterateColimit_app]
  exact IsLocalizedModule.Away.iff_bijective_and_map_bijective s g (τ.app X).hom (σ.app X).hom
    (f.app X).hom (congrArg ModuleCat.Hom.hom (congr_app hf X)) hτ hσ he

end CategoryTheory.NatTrans
