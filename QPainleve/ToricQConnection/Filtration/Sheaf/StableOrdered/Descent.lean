/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Descent
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Descent

/-! # Descent of the stable ordered conditions -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ l, T l ⟶ Y) [∀ l, Flat (f l)]
    (hf : Sieve.ofArrows T f ∈ Scheme.fppfTopology Y)
    {I D : Type*} [Fintype I] {n : I → ℕ} {A : Y.Modules} [MonObj A]
    {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)] [∀ l, Epi (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ l i, Fin (n i) → Γ(T l, ⊤)}
    (hp : ∀ l m, imageSubobject (k l m ≫ a l) =
      imageSubobject ((pullback (f l)).map (j m)))
    (hbt : ∀ l i, ∃ u : Γ(T l, ⊤)ˣ,
      c l i ≫ a l = globalSectionsSmul _ ↑u ≫ ε (pullback (f l)) ≫ (pullback (f l)).map (b i) ∧
        ∀ r, s l i r = (f l).appTop (t i r) * ↑u)
    (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)

include hf hp hbt in
/-- Detect all conditions on a flat family generating an fppf covering
sieve. The grade rank hypothesis is used only to descend a common
diagonal bound. It is required only once the ordered conditions hold. -/
theorem isStableOrdered_iff_forall_baseChange (X : RayDiagram n A) [X.W.X.IsQuasicoherent]
    (hg : ∀ h : IsOrdered j w b t d X, ∀ i r, isVectorBundleOfRank Y (∑ z, d i z)
      (Ordered.grade (⟨X, h⟩ : Ordered j w b t d) i r)) :
    IsStableOrdered j w b t d X ↔ ∀ l, IsStableOrdered (k l) w (c l) (s l) d
      (((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj X) := by
  refine ⟨fun h l ↦ h.baseChange (f l) (a l) (hp l)
    (fun i ↦ ⟨(hbt l i).choose.val, (hbt l i).choose_spec⟩), fun h ↦ ?_⟩
  have hc := Scheme.fppfTopology_le_fpqcTopology _ hf
  have ho := (isOrdered_iff_forall_baseChange f hc a hp hbt w d X).mpr
    (fun l ↦ (h l).toIsOrdered)
  refine ⟨ho, ?_, ?_⟩
  · have he (i) : (⨆ r, filtration X i r) = ⊤ := by
      apply iSup_eq_top_of_pulled_eq_top f hc
      intro l
      simp only [← pulled_eq_imageSubobject]
      exact ho.steps.exhaustive (f l) i
    apply (hasLocalDiagonalIndex_iff_forall_pulled ho.steps.antitone he
      (fun i n _ ↦ hg ho i n) f hc).mpr
    intro l
    have H := (h l).index
    rw [Functor.comp_obj, filtration_restrict, filtration_mapLabelled] at H
    exact H
  · apply (geometricallyIndexStable_iff_forall_baseChange f a hf).mpr
    intro l
    have H := (h l).stable
    simp only [Functor.comp_obj, filtration_restrict, filtration_mapLabelled] at H
    exact H

end AlgebraicGeometry.Scheme.Modules.Filtration
