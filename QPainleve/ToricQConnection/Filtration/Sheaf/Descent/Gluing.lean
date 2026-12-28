/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Family
public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Arrow

/-!
# Gluing filtered structures along specified module isomorphisms

The local modules may be given up to isomorphism. The overlap condition
uses images of the local steps under those very isomorphisms.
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
    (W : Mod Y.Modules A)

local notation "R" l:arg => Functor.obj (Mod.comap (a l))
  (Functor.obj (Functor.mapMod (pullback (f l)) A) W)

variable (X : ∀ l, Filtered (k l) w (r l) (b l) d e)
    (g : ∀ l, (X l).obj.W ≅ (Mod.comap (a l)).obj (((pullback (f l)).mapMod A).obj W))

/-- Transport the local steps to the restrictions of the fixed global module. -/
def transportedStep (l : J) (i : I) (n : ℤ) : Subobject ((pullback (f l)).obj W.X) :=
  Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso (g l)) ((X l).obj.step i n)

theorem transportedStep_def (l : J) (i : I) (n : ℤ) :
    transportedStep f a w d e W X g l i n =
      Subobject.mapIsoToOrderIso ((Mod.forget _).mapIso (g l)) ((X l).obj.step i n) := by rfl

local notation "V" => transportedStep f a w d e W X g

/-- Transport along a chosen module isomorphism preserves all conditions. -/
theorem filteredAt_transportedStep (l : J) :
    filteredAt (k l) w (r l) (b l) d e ⟨R l, V l⟩ := by
  apply (filteredAt _ _ _ _ _ _).prop_of_iso _ (X l).property
  exact (Groupoid.isoEquivHom _ _).symm ⟨g l, fun i n ↦
    (transportedStep_def f a w d e W X g l i n).symm⟩

variable [∀ l, Flat (f l)] [W.X.IsQuasicoherent]

include hf hp hq hc in
/-- The filtration on the fixed module exists uniquely exactly when the transported
steps agree on overlaps. Each prescribed module isomorphism then lifts uniquely. -/
theorem existsUnique_of_isos_iff :
    (∃! U : I → ℤ → Subobject W.X, ∃ hU : filteredAt j w q c d e ⟨W, U⟩,
      ∀ l, ∃! t : X l ⟶
        (Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l)
          (hp l) (hq l) (hc l)).obj ⟨⟨W, U⟩, hU⟩, t.hom.iso = g l) ↔
      ∀ i n, SubobjectsAgree f (M := W.X) (fun l ↦ V l i n) := by
  have ht := existsUnique_steps_iff f hf a p hp hq hc w d e W V
  rw [and_iff_right (filteredAt_transportedStep f a w d e W X g)] at ht
  rw [← ht]
  apply existsUnique_congr
  intro U
  have H (hU : filteredAt j w q c d e ⟨W, U⟩) (l : J) :=
    Filtered.existsUnique_hom_iff (X := X l)
      (Z := (Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l)
        (hp l) (hq l) (hc l)).obj ⟨⟨W, U⟩, hU⟩) (g l)
  constructor
  · rintro ⟨hU, t⟩
    exact ⟨hU, fun l i n ↦ ((H hU l).mp (t l) i n).symm.trans
      (transportedStep_def f a w d e W X g l i n).symm⟩
  · rintro ⟨hU, h⟩
    exact ⟨hU, fun l ↦ (H hU l).mpr fun i n ↦
      (transportedStep_def f a w d e W X g l i n).symm.trans (h l i n).symm⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
