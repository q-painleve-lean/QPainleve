/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Arrow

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
  rw [existsUnique_hom_iff, ← Labelled.existsUnique_hom_iff (X := X.obj) (Z := Z.obj),
    existsUnique_hom_iff_forall_pullLabelled f hf a]
  refine forall_congr' fun l ↦ ?_
  let F := baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l) (hp l) (hq l) (hc l)
  let t := ((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g
  exact (Labelled.existsUnique_hom_iff (X := (F.obj X).obj) (Z := (F.obj Z).obj) t).trans
    (existsUnique_hom_iff (X := F.obj X) (Z := F.obj Z) t).symm

end AlgebraicGeometry.Scheme.Modules.Filtration
