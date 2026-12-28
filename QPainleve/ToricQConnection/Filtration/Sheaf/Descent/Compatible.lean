/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Action
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Steps
import QPainleve.ToricQConnection.Filtration.Sheaf.Descent.Window
import TauCeti.Algebra.Group.Units.Basic

/-!
# Detecting filtered modules on a flat fpqc cover

Local scalars may be different algebras. The generators need only
surject onto the pulled back generators, with compatible action maps.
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
    (w : D → I → ℤ) (X : Labelled I ℤ A) [X.W.X.IsQuasicoherent]

include hf hp hq hc

/-- Detect the module conditions independently of the numerical windows. -/
theorem compatible_iff_forall_baseChange :
    Compatible j w q c X ↔ ∀ l,
      Compatible (k l) w (r l) (b l)
        (((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj X) := by
  refine ⟨fun h l ↦ h.baseChange (f l) (a l) (p l) (hp l) (hq l) (hc l), fun h ↦ ?_⟩
  have H (l : J) := (Compatible.restrict_iff (j := fun m ↦ (pullback (f l)).map (j m))
    (c := fun i ↦ ε (pullback (f l)) ≫ (pullback (f l)).map (c i))
    (w := w) (q := r l) (a l) (p l) (hp l) (hc l) (((pullback (f l)).mapLabelled).obj X)).mp (h l)
  refine ⟨inferInstance, (stepConditions_iff_forall_pulled f hf _).mpr
    (fun l ↦ by
      have h := (H l).universal
      rw [mapLabelled_step] at h
      exact h), ?_, ?_⟩
  · intro m i n
    apply (Action.actionImage_iff_pulled f hf X.W (j m) _ _).mpr
    intro l
    have h := (H l).homogeneous m i n
    rw [mapLabelled_step] at h
    exact h
  · intro i n
    apply (Action.scalar_iff_pulled f hf X.W (c i) _ _ _).mpr
    intro l
    rw [Units.map_val_zpow (hq l)]
    have h := (H l).scalar i n
    rw [mapLabelled_step] at h
    exact h

/-- The entire subcategory predicate is local for an arbitrary Euler
constant. The ambient module is assumed quasi-coherent. -/
theorem filteredAt_iff_forall_baseChange [Fintype I] (d : I → ℤ) (e : ℤ) :
    filteredAt j w q c d e X ↔ ∀ l,
      filteredAt (k l) w (r l) (b l) d e
        ⟨(Mod.comap (a l)).obj (((pullback (f l)).mapMod A).obj X.W),
          fun i n ↦ pulled (f l) (X.step i n)⟩ := by
  simp only [filteredAt_iff]
  rw [compatible_iff_forall_baseChange f hf a p hp hq hc w X, allWindows_iff_forall_pulled f hf,
    ← forall_and]
  refine forall_congr' fun l ↦ ?_
  change Compatible (k l) w (r l) (b l)
    ⟨(Mod.comap (a l)).obj (((pullback (f l)).mapMod A).obj X.W),
      ((pullback (f l)).mapLabelled.obj X).step⟩ ∧ _ ↔ _
  rw [mapLabelled_step]
  rfl

end AlgebraicGeometry.Scheme.Modules.Filtration
