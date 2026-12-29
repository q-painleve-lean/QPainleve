/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparing actions through a monoidal transformation
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace CategoryTheory.Functor

variable {C D E T : Type*} [Category* C] [Category* D] [Category* E] [Category* T]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory T]
    (F : C ⥤ D) [F.LaxMonoidal] (P : D ⥤ T) [P.LaxMonoidal]
    {A W : C} {B X : D} (a : B ⟶ F.obj A) (x : X ⟶ F.obj W)
    (m : B ⊗ X ⟶ X) (k : F.obj (A ⊗ W) ⟶ F.obj W)

/-- A monoidal transformation transports a binary operation to the target functor. -/
@[reassoc] theorem μ_comp_map_comp_app
    {H G : C ⥤ T} [H.LaxMonoidal] [G.LaxMonoidal] (τ : H ⟶ G) [NatTrans.IsMonoidal τ]
    {Z : C} (k : A ⊗ W ⟶ Z) :
    μ H A W ≫ H.map k ≫ τ.app Z = (τ.app A ⊗ₘ τ.app W) ≫ μ G A W ≫ G.map k :=
  (congrArg (μ H A W ≫ ·) (τ.naturality k)).trans
    (NatTrans.IsMonoidal.tensor_assoc (τ := τ) A W (G.map k))

/-- Tensoring by compatible morphisms commutes with a monoidal comparison
to a composite functor. -/
theorem whiskerLeft_comp_μ_comp_app {H : C ⥤ T} [H.LaxMonoidal]
    (τ : H ⟶ F ⋙ P) [NatTrans.IsMonoidal τ] (M : C) {Z : T}
    (b : Z ⟶ P.obj B) (c : Z ⟶ H.obj A) (hc : c ≫ τ.app A = b ≫ P.map a) :
    (H.obj M ◁ c ≫ μ H M A) ≫ τ.app (M ⊗ A) =
      τ.app M ▷ Z ≫ (P.obj (F.obj M) ◁ b ≫ μ P (F.obj M) B) ≫
        P.map (F.obj M ◁ a ≫ μ F M A) := by
  rw [Category.assoc, NatTrans.IsMonoidal.tensor (τ := τ),
    tensorHom_def'_assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hc,
    whisker_exchange_assoc,
    comp_μ, Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← μ_natural_right_assoc]
  rfl

/-- The equation comparing two binary operations is preserved by a further
lax monoidal functor, using the tensorator of the composite. -/
@[reassoc] theorem map_tensorHom_comp_μ_comp_map
    (h : m ≫ x = (a ⊗ₘ x) ≫ μ F A W ≫ k) :
    (P.map a ⊗ₘ P.map x) ≫ μ (F ⋙ P) A W ≫ P.map k =
      μ P B X ≫ P.map m ≫ P.map x := by
  rw [comp_μ, Category.assoc, μ_natural_assoc, ← P.map_comp, ← P.map_comp, ← h, P.map_comp]

variable (G : C ⥤ E) [G.LaxMonoidal] (Q : E ⥤ T) [Q.LaxMonoidal]
    {B' X' : E} (b : B' ⟶ G.obj A) (y : X' ⟶ G.obj W)
    (n : B' ⊗ X' ⟶ X') (l : G.obj (A ⊗ W) ⟶ G.obj W)

/-- Compatibility of transported operations can be checked on the original
operations whenever the input comparison is epi and the output comparison mono. -/
theorem tensorHom_comp_map_iff
    (τ : F ⋙ P ⟶ G ⋙ Q) [NatTrans.IsMonoidal τ]
    (α : P.obj B ⟶ Q.obj B') (β : P.obj X ⟶ Q.obj X')
    (ha : P.map a ≫ τ.app A = α ≫ Q.map b)
    (hx : P.map x ≫ τ.app W = β ≫ Q.map y)
    (hm : m ≫ x = (a ⊗ₘ x) ≫ μ F A W ≫ k)
    (hn : n ≫ y = (b ⊗ₘ y) ≫ μ G A W ≫ l)
    [Epi (P.map a ⊗ₘ P.map x)] [Epi (μ (F ⋙ P) A W)] [Mono (Q.map y)] :
    P.map k ≫ τ.app W = τ.app (A ⊗ W) ≫ Q.map l ↔
      μ P B X ≫ P.map m ≫ β = (α ⊗ₘ β) ≫ μ Q B' X' ≫ Q.map n := by
  rw [← cancel_epi (μ (F ⋙ P) A W), ← cancel_epi (P.map a ⊗ₘ P.map x),
    map_tensorHom_comp_μ_comp_map_assoc F P a x m k hm, hx, NatTrans.IsMonoidal.tensor_assoc,
    tensorHom_comp_tensorHom_assoc, ha, hx, ← tensorHom_comp_tensorHom_assoc,
    map_tensorHom_comp_μ_comp_map G Q b y n l hn]
  simp only [← Category.assoc, cancel_mono]

end CategoryTheory.Functor
