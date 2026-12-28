/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mon

/-! # Monoid homomorphisms from comparisons with composites -/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

namespace CategoryTheory.NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal]

/-- At a monoid object a monoidal transformation out of a composite
respects the monoid structure obtained by applying the two functors
successively. -/
theorem isMonHom_app_of_comp (t : F ⋙ G ⟶ H) [IsMonoidal t] (A : C) [MonObj A] :
    IsMonHom (M := G.obj (F.obj A)) (t.app A) := by
  let e := (Functor.mapMonCompIso (F := F) (G := G)).inv ≫ Functor.mapMonNatTrans t
  have he := (e.app (Mon.mk A)).isMonHom_hom
  change IsMonHom (M := G.obj (F.obj A)) (𝟙 _ ≫ t.app A) at he
  rwa [Category.id_comp] at he

end CategoryTheory.NatTrans
