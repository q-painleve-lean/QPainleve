/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Action

/-!
# Detecting filtered arrows

An isomorphism of modules gives at most one arrow of filtered objects.
This lift can be tested after base change and restriction of scalars,
even along noninvertible algebra comparisons.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

namespace Filtered

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I D : Type*} [Fintype I]
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {d : I → ℤ} {e : ℤ}
    {X Z : Filtered j w q c d e}

/-- An isomorphism lifts exactly when it carries every step onto the corresponding step. -/
theorem existsUnique_hom_iff (g : X.obj.W ≅ Z.obj.W) :
    (∃! a : X ⟶ Z, a.hom.iso = g) ↔
      ∀ i n, Subobject.mapIsoToOrderIso ((Mod.forget A).mapIso g)
        (X.obj.step i n) = Z.obj.step i n := by
  constructor
  · rintro ⟨a, rfl, _⟩
    exact a.hom.map_step
  · intro h
    exact ⟨ObjectProperty.homMk ⟨g, h⟩, rfl,
      fun _ he ↦ by apply ObjectProperty.hom_ext; apply Labelled.hom_ext; exact he⟩

end Filtered

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ l, T l ⟶ Y)
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {I D : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {q : Γ(Y, ⊤)ˣ} {r : ∀ l, Γ(T l, ⊤)ˣ}
    {c : I → (𝟙_ Y.Modules ⟶ A)} {b : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    (p : ∀ l m, K l m ⟶ (pullback (f l)).obj (L m)) [∀ l m, Epi (p l m)]
    (hp : ∀ l m, k l m ≫ a l = p l m ≫ (pullback (f l)).map (j m))
    (hq : ∀ l, (f l).appTop ↑q = ↑(r l))
    (hc : ∀ l i, b l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (c i))
    (w : D → I → ℤ)
    [Fintype I] (d : I → ℤ) (e : ℤ)
    {X Z : Filtered j w q c d e}

include hf hp hq hc in
/-- The arrow criterion is local for an arbitrary fpqc covering family.
Each member is allowed its own comparison of algebras. -/
theorem Filtered.existsUnique_hom_iff_forall_baseChange (g : X.obj.W ≅ Z.obj.W) :
    (∃! t : X ⟶ Z, t.hom.iso = g) ↔
    ∀ l, ∃! t :
        (baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l) (hp l) (hq l) (hc l)).obj X ⟶
        (baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l) (hp l) (hq l) (hc l)).obj Z,
      t.hom.iso = ((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g := by
  let F (l : J) := baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l) (hp l) (hq l) (hc l)
  have he (l : J) := existsUnique_hom_iff (X := (F l).obj X) (Z := (F l).obj Z)
    (((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g)
  rw [existsUnique_hom_iff]
  constructor
  · intro h l
    apply (he l).mpr
    intro i n
    exact (mapIso_iff_pulled f hf _ _ _).mp (h i n) l
  · intro h i n
    exact (mapIso_iff_pulled f hf _ _ _).mpr fun l ↦ (he l).mp (h l) i n

end AlgebraicGeometry.Scheme.Modules.Filtration
