/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Linear.Basic

/-! # Adjunction with an identified target -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive]
  (K : C) {M : C} {N : D} (e : M ≅ G.obj N)

/-- The additive adjunction bijection for maps into an object identified with `G N`. -/
def homAddEquivOfIso : (K ⟶ M) ≃+ (F.obj K ⟶ N) :=
  (Linear.homCongr ℤ (Iso.refl K) e).toAddEquiv.trans (adj.homAddEquiv K N).symm

@[simp] theorem homAddEquivOfIso_apply (f : K ⟶ M) :
    adj.homAddEquivOfIso K e f = F.map (f ≫ e.hom) ≫ adj.counit.app N := by
  change (adj.homAddEquiv K N).symm ((𝟙 K ≫ f) ≫ e.hom) = _
  rw [Category.id_comp, homAddEquiv_symm_apply, homEquiv_counit]

@[simp] theorem homAddEquivOfIso_symm_apply (g : F.obj K ⟶ N) :
    (adj.homAddEquivOfIso K e).symm g = adj.unit.app K ≫ G.map g ≫ e.inv := by
  rw [homAddEquivOfIso, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    homAddEquiv_apply, homEquiv_unit]
  change 𝟙 K ≫ (adj.unit.app K ≫ G.map g) ≫ e.inv = _
  rw [Category.id_comp, Category.assoc]

end CategoryTheory.Adjunction
