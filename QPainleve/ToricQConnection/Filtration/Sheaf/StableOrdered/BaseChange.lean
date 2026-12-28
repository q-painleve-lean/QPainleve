/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.BaseChange
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange

/-! # Pullback on the stable ordered groupoids -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

variable {Y T : Scheme.{u}} {I D : Type*} [Fintype I] {n : I → ℕ}
    {A : Y.Modules} [MonObj A] {B : T.Modules} [MonObj B]
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a] [Epi a]
    {L : D → Y.Modules} {K : D → T.Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : I → (𝟙_ T.Modules ⟶ B)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ i, Fin (n i) → Γ(T, ⊤)}
    {d : ∀ i, Fin (n i) → ℕ}
    (hp : ∀ m, imageSubobject (k m ≫ a) = imageSubobject ((pullback f).map (j m)))
    (hbt : ∀ i, ∃ u : Γ(T, ⊤),
      c i ≫ a = globalSectionsSmul _ u ≫ ε (pullback f) ≫ (pullback f).map (b i) ∧
        ∀ r, s i r = f.appTop (t i r) * u)

include hp hbt in
/-- Pullback preserves all the stable ordered conditions, also for
nonflat morphisms and without any assumption on differences of scalars. -/
theorem IsStableOrdered.baseChange {X : RayDiagram n A} (h : IsStableOrdered j w b t d X) :
    IsStableOrdered k w c s d (((pullback f).mapLabelled ⋙ Labelled.restrict a).obj X) := by
  refine ⟨h.toIsOrdered.baseChange f a hp hbt, ?_, ?_⟩
  · rw [Functor.comp_obj, filtration_restrict, filtration_mapLabelled]
    exact h.index.baseChange f
  · simp only [Functor.comp_obj, filtration_restrict, filtration_mapLabelled]
    exact h.stable.baseChange f a

namespace StableOrdered

/-- Pullback of stable ordered diagrams. -/
@[expose] def baseChange : StableOrdered j w b t d ⥤ StableOrdered k w c s d :=
  ObjectProperty.lift (IsStableOrdered k w c s d)
    (forget ⋙ Ordered.baseChange f a hp hbt ⋙
      ObjectProperty.ι (IsOrdered k w c s d))
    (fun X ↦ X.property.baseChange f a hp hbt)

/-- Forgetting the two index conditions commutes with base change. -/
theorem baseChange_comp_forget :
    baseChange (w := w) (d := d) f a hp hbt ⋙ forget =
      forget ⋙ Ordered.baseChange f a hp hbt := by rfl

local notation "F" => baseChange (w := w) (d := d) f a hp hbt

/-- The underlying diagram is obtained by pulling back its labels and
restricting the resulting action along the algebra comparison. -/
@[simp] theorem baseChange_obj (X : StableOrdered j w b t d) :
    ((F).obj X).obj = ((pullback f).mapLabelled ⋙ Labelled.restrict a).obj X.obj := by rfl

/-- The pullback identification on modules, used to transport the
filtration and flags to the pulled-back ambient sheaf. -/
theorem baseChange_module (X : StableOrdered j w b t d) :
    ((F).obj X).obj.W = (Mod.comap a).obj (((pullback f).mapMod A).obj X.obj.W) := by rfl

@[simp] theorem baseChange_filtration (X : StableOrdered j w b t d) (i : I) (r : ℤ) :
    (Subobject.map (eqToHom (congrArg Mod.X (baseChange_module f a hp hbt X)))).obj
      (filtration ((F).obj X).obj i r) = pulled f (filtration X.obj i r) :=
  (Subobject.map_id _).trans (Ordered.baseChange_filtration f a hp hbt (forget.obj X) i r)

@[simp] theorem baseChange_flag (X : StableOrdered j w b t d) (i : I) (r : Fin (n i + 1)) :
    (Subobject.map (eqToHom (congrArg Mod.X (baseChange_module f a hp hbt X)))).obj
      (flag ((F).obj X).obj i r) = pulled f (flag X.obj i r) :=
  (Subobject.map_id _).trans (Ordered.baseChange_flag f a hp hbt (forget.obj X) i r)

@[simp] theorem baseChange_map_hom {X Z : StableOrdered j w b t d} (g : X ⟶ Z) :
    ((F).map g).hom.iso.hom.hom =
      eqToHom (congrArg Mod.X (baseChange_module f a hp hbt X)) ≫
        (pullback f).map g.hom.iso.hom.hom ≫
          eqToHom (congrArg Mod.X (baseChange_module f a hp hbt Z)).symm := by
  exact (Category.id_comp _).symm.trans (congrArg (fun g ↦ 𝟙 _ ≫ g) (Category.comp_id _).symm)

end StableOrdered

end AlgebraicGeometry.Scheme.Modules.Filtration
