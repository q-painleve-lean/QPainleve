/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.BaseChange

/-! # Intertwiners of modules pulled back from two different scalar objects -/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace CategoryTheory.Mod

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {A : C} [MonObj A] {B : D} [MonObj B] {R : E} [MonObj R]
    (F : C ⥤ E) (G : D ⥤ E) [F.LaxMonoidal] [G.LaxMonoidal]
    (a : R ⟶ F.obj A) (b : R ⟶ G.obj B) [IsMonHom a] [IsMonHom b]

/-- A common restriction of scalars detects the intertwining identity for
the comparison of the two acting objects. The comparison need not be invertible. -/
theorem baseChange_intertwine {M : Mod C A} {N : Mod D B}
    [Epi (a ▷ F.obj M.X)] (c : F.obj A ⟶ G.obj B) (hc : a ≫ c = b)
    (t : (baseChange F a).obj M ⟶ (baseChange G b).obj N) :
    Functor.LaxMonoidal.μ F A M.X ≫ F.map γ[A, M.X] ≫ t.hom =
      (c ⊗ₘ t.hom) ≫ Functor.LaxMonoidal.μ G B N.X ≫ G.map γ[B, N.X] := by
  apply (cancel_epi (a ▷ F.obj M.X)).mp
  have h := t.isModHom.smul_hom
  erw [baseChange_smul, baseChange_smul, Category.assoc, Category.assoc] at h
  erw [whiskerRight_comp_tensorHom_assoc, hc, tensorHom_def', Category.assoc]
  exact h

end CategoryTheory.Mod
