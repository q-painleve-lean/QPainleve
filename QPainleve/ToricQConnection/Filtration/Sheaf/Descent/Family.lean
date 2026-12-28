/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Compatible

/-!
# Effective descent of filtrations on a fixed module

Local actions are obtained from the given module by restriction of
scalars. A filtration on each local module glues exactly when the
corresponding steps match on overlaps. The descended filtration on
the given module is unique as a family of subobjects.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ l, T l ⟶ Y) [∀ l, Flat (f l)]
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
    (W : Mod Y.Modules A) [W.X.IsQuasicoherent]

local notation "R" l:arg => Functor.obj (Mod.comap (a l))
  (Functor.obj (Functor.mapMod (pullback (f l)) A) W)

variable (V : ∀ l, I → ℤ → Subobject ((pullback (f l)).obj W.X))

include hf hp hq hc in
/-- Existence and uniqueness of a filtration with specified local steps. -/
theorem existsUnique_steps_iff :
    (∃! U : I → ℤ → Subobject W.X, filteredAt j w q c d e ⟨W, U⟩ ∧
      ∀ l i n, pulled (f l) (U i n) = V l i n) ↔
    (∀ l, filteredAt (k l) w (r l) (b l) d e ⟨R l, V l⟩) ∧
      ∀ i n, SubobjectsAgree f (M := W.X) (fun l ↦ V l i n) := by
  constructor
  · rintro ⟨U, ⟨hu, he⟩, _⟩
    have H := (filteredAt_iff_forall_baseChange f hf a p hp hq hc w ⟨W, U⟩ d e).mp hu
    constructor
    · intro l
      rw [← show (fun i n ↦ pulled (f l) (U i n)) = V l from funext fun i ↦ funext (he l i)]
      have h := H l
      change filteredAt (k l) w (r l) (b l) d e
        ⟨(R l), ((pullback (f l)).mapLabelled.obj ⟨W, U⟩).step⟩ at h
      rw [mapLabelled_step] at h
      exact h
    · intro i n
      simp only [← he, pulled_eq_imageSubobject]
      exact subobjectsAgree_pulled f (U i n)
  · rintro ⟨hv, ha⟩
    have hx (i : I) (n : ℤ) := existsUnique_subobject_of_subobjectsAgree f hf _
      (fun l ↦ (filteredAt_iff.mp (hv l)).1.universal.quasi i n) (ha i n)
    choose U hu using fun i n ↦ (hx i n).exists
    have he (l : J) (i : I) (n : ℤ) : pulled (f l) (U i n) = V l i n :=
      (pulled_eq_imageSubobject _ _).trans ((hu i n).2 l)
    refine ⟨U, ⟨?_, he⟩, ?_⟩
    · apply (filteredAt_iff_forall_baseChange f hf a p hp hq hc w ⟨W, U⟩ d e).mpr
      intro l
      have hh := hv l
      rw [← show (fun i n ↦ pulled (f l) (U i n)) = V l from funext fun i ↦ funext (he l i)] at hh
      change filteredAt (k l) w (r l) (b l) d e
        ⟨R l, ((pullback (f l)).mapLabelled.obj ⟨W, U⟩).step⟩
      rw [mapLabelled_step]
      exact hh
    · intro U' hU'
      funext i n
      apply eq_of_pulled_eq f hf
      intro l
      rw [← pulled_eq_imageSubobject, ← pulled_eq_imageSubobject, hU'.2 l, he]

end AlgebraicGeometry.Scheme.Modules.Filtration
