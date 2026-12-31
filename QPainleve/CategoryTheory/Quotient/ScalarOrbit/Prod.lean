/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.CategoryTheory.Functor.Prod
public import QPainleve.CategoryTheory.Quotient.ScalarOrbit

/-! # Recording a functor together with an arrow modulo scalars -/

public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace MonoidHom

variable {C D G : Type*} [Category* C] [Category* D] [Group G]
    (s : G →* Aut (𝟭 C)) (F : C ⥤ D)

local notation "Q" => Quotient.functor (scalarOrbit s)
local notation "a" g:arg X:arg => NatTrans.app (Iso.hom (Aut.asIso (s g))) X

/-- Fullness of the pair means each scalar orbit realizes every prescribed
value under the second functor. -/
theorem full_prod'_scalarOrbit_iff :
    ((Q).prod' F).Full ↔ ∀ {X Y} (f : X ⟶ Y) (e : F.obj X ⟶ F.obj Y),
      ∃ g, F.map (f ≫ a g Y) = e := by
  constructor
  · intro h X Y f e
    obtain ⟨k, hk⟩ := ((Q).prod' F).map_surjective (X := X) (Y := Y) ((Q).map f ×ₘ e)
    have hq : (Q).map f = (Q).map k := congrArg (·.1) hk.symm
    obtain ⟨g, rfl⟩ := (scalarOrbit_iff _ _ _).mp ((Quotient.functor_map_eq_iff _ _ _).mp hq)
    exact ⟨g, congrArg (·.2) hk⟩
  · intro h
    refine ⟨fun {X Y} e ↦ ?_⟩
    obtain ⟨f, hf⟩ := (Q).map_surjective (X := X) (Y := Y) e.1
    obtain ⟨g, hg⟩ := h f e.2
    exact ⟨f ≫ a g Y, by ext <;> simp [hf, hg]⟩

/-- Faithfulness of the pair only requires uniqueness of the normalized
arrow, even if several scalars can give that arrow. -/
theorem faithful_prod'_scalarOrbit_iff :
    ((Q).prod' F).Faithful ↔ ∀ {X Y} (f : X ⟶ Y) (g : G),
      F.map (f ≫ a g Y) = F.map f → f ≫ a g Y = f := by
  constructor
  · intro h X Y f g hg
    apply ((Q).prod' F).map_injective
    ext <;> simp [hg]
  · intro h
    refine ⟨fun {X Y} {f k} e ↦ ?_⟩
    have hq : (Q).map f = (Q).map k := congrArg (·.1) e
    obtain ⟨g, rfl⟩ := (scalarOrbit_iff _ _ _).mp ((Quotient.functor_map_eq_iff _ _ _).mp hq)
    exact (h f g (congrArg (·.2) e.symm)).symm

/-- Above the scalar class of an object, the second component is determined
up to isomorphism. -/
theorem mem_essImage_prod'_scalarOrbit_iff (X : C) (Y : D) :
    ((Q).prod' F).essImage ((Q).obj X, Y) ↔ Nonempty (F.obj X ≅ Y) :=
  Functor.mem_essImage_prod'_iff _ _ X Y fun Z ⟨e⟩ ↦ by
    obtain ⟨i, _⟩ := (Q).mapIso_surjective (X := Z) (Y := X) e
    exact ⟨i⟩

end MonoidHom
