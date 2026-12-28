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

variable (X : ∀ l, Filtered (k l) w (r l) (b l) d e)
    (g : ∀ l, (X l).obj.W ≅ (Mod.comap (a l)).obj (((pullback (f l)).mapMod A).obj W))

local notation "V " l:arg => Labelled.transport (ObjectProperty.FullSubcategory.obj (X l)) (g l)

variable [∀ l, Flat (f l)] [W.X.IsQuasicoherent]

include hf hp hq hc in
/-- The filtration on the fixed module exists uniquely exactly when the transported
steps agree on overlaps. Each prescribed module isomorphism then lifts uniquely. -/
theorem existsUnique_of_isos_iff :
    (∃! U : I → ℤ → Subobject W.X, ∃ hU : filteredAt j w q c d e ⟨W, U⟩,
      ∀ l, ∃! t : X l ⟶
        (Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l)
          (hp l) (hq l) (hc l)).obj ⟨⟨W, U⟩, hU⟩, t.hom.iso = g l) ↔
      ∀ i n, SubobjectsAgree f (M := W.X) (fun l ↦ (V l).step i n) := by
  have ht := existsUnique_steps_iff f hf a p hp hq hc w d e W (fun l ↦ (V l).step)
  have hv (l : J) : filteredAt (k l) w (r l) (b l) d e (V l) :=
    (filteredAt _ _ _ _ _ _).prop_of_iso ((X l).obj.transportIso (g l)) (X l).property
  refine Iff.trans ?_ (ht.trans (and_iff_right hv))
  apply existsUnique_congr
  intro U
  have H (hU : filteredAt j w q c d e ⟨W, U⟩) (l : J) :=
    Filtered.existsUnique_hom_iff (X := X l)
      (Z := (Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l) (p l)
        (hp l) (hq l) (hc l)).obj ⟨⟨W, U⟩, hU⟩) (g l)
  constructor
  · rintro ⟨hU, t⟩
    refine ⟨hU, fun l i n ↦ ?_⟩
    rw [← Filtered.baseChange_step (w := w) (d := d) (e := e) (f l) (a l) (p l)
      (hp l) (hq l) (hc l) ⟨⟨W, U⟩, hU⟩ i n]
    exact ((H hU l).mp (t l) i n).symm
  · rintro ⟨hU, h⟩
    refine ⟨hU, fun l ↦ (H hU l).mpr fun i n ↦ ?_⟩
    rw [Filtered.baseChange_step]
    exact (h l i n).symm

end AlgebraicGeometry.Scheme.Modules.Filtration
