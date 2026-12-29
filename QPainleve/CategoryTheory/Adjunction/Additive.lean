/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Adjunction with an identified target -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.Additive]
  (K : C) {M : C} {N : D} (e : M ≅ G.obj N)

/-- The additive adjunction bijection for maps into an object identified with `G N`. -/
def homAddEquivOfIso : (K ⟶ M) ≃+ (F.obj K ⟶ N) :=
  ({ e.homToEquiv with map_add' := fun f g ↦ Preadditive.add_comp _ _ _ f g e.hom } :
    (K ⟶ M) ≃+ (K ⟶ G.obj N)).trans (adj.homAddEquiv K N).symm

@[simp] theorem homAddEquivOfIso_apply (f : K ⟶ M) :
    adj.homAddEquivOfIso K e f = F.map (f ≫ e.hom) ≫ adj.counit.app N := by
  change (adj.homAddEquiv K N).symm (f ≫ e.hom) = _
  rw [homAddEquiv_symm_apply, homEquiv_counit]

@[simp] theorem homAddEquivOfIso_symm_apply (g : F.obj K ⟶ N) :
    (adj.homAddEquivOfIso K e).symm g = adj.unit.app K ≫ G.map g ≫ e.inv := by
  rw [homAddEquivOfIso, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    homAddEquiv_apply, homEquiv_unit]
  exact Category.assoc _ _ _

end CategoryTheory.Adjunction
